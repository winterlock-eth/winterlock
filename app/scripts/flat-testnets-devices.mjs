// Several devices that pay from one wallet, on local copies of the test networks with their real
// chain IDs (flat-testnet-local.mjs), through a relayer checkout's testnet mode (RELAYER_DIR, one
// that has POST /flat/device and /flat/remove). Two browser profiles, each with the packaged side
// panel:
//
//   1. the first makes a wallet: its manager key is in that browser, or on the offline phone, the
//      signer app's own core (flat-phone-core.mjs);
//   2. "Add a device" there gives a code, "Join a wallet" in the second one takes it and answers;
//      both show the same address and the same eight words, and the manager's key adds the second;
//   3. both pay through the relayer, each with its own key, which the relayer's quote names;
//   4. the first removes the second, which then says that it can't pay any more, and joins again.
//
// The panels read the chain through a proxy that passes reads only, and any https request they make
// fails the run, but for those to Safe's service and for prices, which get no answer (keepLocal).
// Run with npm run flat:testnets:devices, for all or the cases given after --: a chain ID, and
// "browser" or "phone" for where the manager's key is. FLAT_TESTNETS_VERBOSE=1 shows the relayer,
// FLAT_TESTNETS_SHOTS=<dir> keeps pictures of the screens.
import assert from 'node:assert/strict'
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect } from '@playwright/test'
import { getAddress, parseAbi, parseEther, toHex } from 'viem'
import { buildLocalExtension, el, keepLocal, openSend, openSidePanel } from './flat-panel.mjs'
import { buildPhone, phoneCore } from './flat-phone-core.mjs'
import { relayProxies } from './flat-relay-proxies.mjs'
import { startTestnetCopy, startTestnetRelayer } from './flat-testnet-local.mjs'

const PASSWORD = 'disposable local test'
/** Anvil's gas price is far above the networks', so more than a relayer gives there. */
const FIRST_ETH = parseEther('0.05')
/** More blocks than any network's outcome needs to be final (src/lib/flat-chain-params.ts). */
const FINAL = 3_001
const NETWORKS = { 11155111: 'Sepolia', 421614: 'Arbitrum Sepolia', 84532: 'Base Sepolia' }
const SAFE = parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)'])
const to = getAddress('0x2222222222222222222222222222222222222222')
const FIRST = 1n << 64n
const SECOND = FIRST + (1n << 32n)
const SHOTS = process.env.FLAT_TESTNETS_SHOTS
const deviceRow = block => `document.querySelector('[data-testid="security-row"][data-row="device-${block}"]')`

async function run(chain, words) {
  const name = `${NETWORKS[chain]}, the words’ key ${words === 'phone' ? 'on the phone' : 'in the browser'}`
  const dir = mkdtempSync(join(tmpdir(), 'flat-testnets-devices-'))
  const open = []
  let copy, relayer, proxies
  try {
    copy = await startTestnetCopy(chain)
    const { client } = copy
    relayer = await startTestnetRelayer(copy, chain, dir, { FIRST_ETH_WEI: FIRST_ETH })
    proxies = await relayProxies(copy.url, relayer.url)
    const { posts, failures } = proxies
    const sent = path => posts.filter(p => p.path === path)
    const out = join(dir, 'package')
    // the other networks' RPCs are a closed port, so nothing reaches a public endpoint
    buildLocalExtension(out, { wallet: true, rpc: '', relayer: proxies.relay, env: {
      VITE_FLAT_NETWORKS: 'testnets',
      ...Object.fromEntries(Object.keys(NETWORKS).map(id => [`VITE_FLAT_RPC_${id}`, Number(id) === chain ? proxies.rpc : 'http://127.0.0.1:9'])),
    } })

    /** A browser with the extension, at the welcome. */
    async function browser(profile) {
      const { browser, panel } = await openSidePanel(join(dir, profile), out)
      open.push({ browser, panel })
      await keepLocal(panel, failures)
      const see = (id, timeout = 90_000) => panel.until(el(id) + ' !== null', `${profile}: ${id}`, timeout)
      const at = {
        panel, see,
        text: id => panel.eval(el(id) + '.textContent'),
        value: id => panel.eval(el(id) + '.value'),
        set: (id, text) => panel.eval(`${el(id)}.value = ${JSON.stringify(text)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`),
        async hold(id) {
          await panel.until(`${el(id)} && !${el(id)}.disabled`, `${profile}: ${id}`, 90_000)
          await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
        },
        to: route => panel.eval(`location.hash = '#${route}'`),
        async password() {
          await see('password-new')
          for (const id of ['password-new', 'password-again']) await at.set(id, PASSWORD)
          await panel.click('password-set')
        },
        /** With FLAT_TESTNETS_SHOTS: the whole panel, as <dir>/<name>.png. */
        async shot(file) {
          if (!SHOTS) return
          mkdirSync(SHOTS, { recursive: true })
          const { cssContentSize: size } = await panel.send('Page.getLayoutMetrics')
          const { data } = await panel.send('Page.captureScreenshot', { format: 'png', captureBeyondViewport: true, clip: { x: 0, y: 0, width: size.width, height: size.height, scale: 1 } })
          writeFileSync(join(SHOTS, `${words}-${file}.png`), Buffer.from(data, 'base64'))
        },
        /** 0.0001 ETH through the relayer, quoted for the key in `row`. */
        async pay(row) {
          const amount = parseEther('0.0001')
          const before = await client.getBalance({ address: to })
          await at.to('/')
          await openSend(panel)
          await at.set('to-input', to)
          await at.set('amount-input', '0.0001')
          await panel.click('review')
          await see('hold-send')
          assert.deepEqual(JSON.parse(sent('/quote').at(-1).body).rows, { [owner]: String(row) })
          const count = sent('/transactions').length
          await at.hold('hold-send')
          let id
          await expect.poll(async () => {
            id = sent('/transactions').slice(count).at(-1)?.json?.id
            return !!id && (await client.getLogs({ address: safe, event: SAFE[0], args: { txHash: id }, fromBlock: 0n })).length
          }, { message: 'the relayer’s transaction', timeout: 90_000 }).toBe(1)
          // no time passes: a request's deadline is checked against this computer's clock too
          await client.request({ method: 'anvil_mine', params: [toHex(FINAL), '0x0'] })
          await panel.until(`${el('done')}?.dataset.status === 'paid'`, 'paid', 90_000)
          assert.equal(await client.getBalance({ address: to }), before + amount)
        },
      }
      return at
    }

    // 1. the wallet
    const a = await browser('first')
    const phone = words === 'phone' ? await phoneCore(join(dir, 'phone'), () => a.panel, buildPhone(true)) : undefined
    await a.see('welcome-create')
    if (phone) await a.to('/setup/device/phone')
    else await a.panel.click('welcome-create')
    await a.password()
    await a.see('network-choice')
    await a.panel.eval(`document.querySelector('[data-testid="network-option"][data-chain="${chain}"]').click()`)
    await a.panel.click('network-continue')
    await phone?.pair()
    await a.see('wallet-confirm')
    const safe = getAddress(await a.panel.eval(el('wallet-safe') + '.dataset.value'))
    const owner = getAddress(await a.panel.eval(el('wallet-owner') + '.dataset.value'))
    await a.hold('wallet-confirm')
    await phone?.approve()
    await a.see('ready-over-done')
    await a.panel.click('ready-over-done')

    // 2. the second browser joins it
    const b = await browser('second')
    /** The second browser joins by the first one's code; the words' key adds it. */
    async function add() {
      await a.to('/security/devices/add')
      await a.see('join-code')
      const code = await a.value('join-code')
      await a.shot('add')
      await b.see('join-code-entry')
      await b.set('join-code-entry', code)
      await b.panel.until(`!${el('join-next')}.disabled`, 'Next')
      await b.panel.click('join-next')
      await b.see('join-answer')
      assert.equal(getAddress(await b.panel.eval(el('join-safe') + '.dataset.value')), safe)
      const check = await b.panel.eval(el('join-words') + ".querySelector('dd').firstElementChild.firstChild.textContent")
      await b.shot('join')
      await a.set('join-answer-entry', await b.value('join-answer-text'))
      await a.panel.until(`!${el('device-add-next')}.disabled`, 'Next')
      await a.panel.click('device-add-next')
      await a.see('new-device-code')
      assert.match(check, /^([a-z]+ ){7}[a-z]+/)
      assert.ok((await a.text('new-device-code')).includes(check.trim()), 'the same words')
      await a.shot('review')
      await a.hold('device-add-hold')
      await phone?.approve()
      await a.see('device-added')
      // it looks every few seconds, and then opens the wallet by itself
      await b.panel.until(`${el('safe')} !== null`, 'the second browser’s wallet', 90_000)
      return check
    }
    await b.see('welcome-create')
    await b.panel.click('go-setup')
    await b.panel.click('welcome-join')
    await b.password()
    await add()
    assert.equal(sent('/flat/device').length, 1)
    assert.equal(JSON.parse(sent('/flat/device')[0].body).row, String(SECOND))
    console.log(`${name}: a second browser joined.`)

    // 3. both pay
    await b.pay(SECOND)
    if (!phone) await a.pay(FIRST)
    await b.pay(SECOND)
    console.log(`${name}: ${phone ? 'the second browser' : 'both'} paid.`)
    // the second one shows the list, and changes nothing in it
    await b.to('/security/devices')
    await b.see('device-list')
    assert.equal(await b.panel.eval(`${el('device-add-go')} === null && ${el('devices-elsewhere')} !== null`), true)
    await b.panel.eval(deviceRow(0) + '.click()')
    await b.see('device-code')
    assert.equal(await b.panel.eval(`${el('device-remove')} === null`), true)

    // 4. removed, and joined again
    await a.to('/security/devices')
    await a.panel.until(deviceRow(1) + ' !== null', 'the second browser in the list', 90_000)
    await a.shot('list')
    await a.panel.eval(deviceRow(1) + '.click()')
    await a.see('device-remove')
    await a.panel.click('device-remove')
    await a.hold('removal-hold')
    await phone?.approve()
    await a.see('device-removed')
    assert.deepEqual(sent('/flat/remove').map(p => [p.status, JSON.parse(p.body).rows]), [[200, [String(SECOND)]]])
    await a.panel.click('devices-back')
    await a.panel.until(`${deviceRow(0)} !== null && ${deviceRow(1)} === null`, 'the list without it', 90_000)
    await b.to('/')
    await b.see('key-gone')
    await b.shot('gone')
    await b.panel.click('join-again')
    await add()
    await b.pay(SECOND)
    assert.equal(sent('/flat/setup').length, 1)
    console.log(`${name}: removed, joined again, and paid.`)
    for (const { panel } of open) assert.deepEqual(panel.problems, [])
    assert.deepEqual(failures, [])
  } catch (e) {
    // what the relayer took or refused, without the signed bytes
    console.error(proxies?.posts.slice(-3).map(p => [p.path, p.status, p.json?.error ?? p.json?.status]), proxies?.failures)
    for (const { panel } of open) console.error(panel.problems, await panel.eval('location.hash + " " + document.body.innerText.slice(0, 1200)').catch(() => 'closed'))
    throw e
  } finally {
    for (const { browser, panel } of open) {
      panel.close()
      await browser.close()
    }
    await proxies?.close()
    await relayer?.stop()
    copy?.proc.kill()
    rmSync(dir, { recursive: true, force: true })
  }
}

const args = process.argv.slice(2)
const pick = (all, given) => given.length ? all.filter(x => given.includes(String(x))) : all
for (const chain of pick([84532, 11155111, 421614], args.filter(a => /^\d+$/.test(a))))
  for (const words of pick(['browser', 'phone'], args.filter(a => !/^\d+$/.test(a)))) await run(chain, words)

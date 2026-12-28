// A wallet whose keys the offline phone holds, on local copies of the three test networks with
// their real chain IDs (flat-testnet-local.mjs), through a relayer checkout's testnet mode
// (RELAYER_DIR). The phone is the signer app's own core as it ships, without the feature that lets
// it sign for local chains (flat-phone-core.mjs), so it derives the wallet's own Safe itself.
//
//   Sepolia: setup, an ETH payment with the relayer's fee, a USDC payment, a cancellation of a
//     payment the relayer never got, and a site's messages;
//   Arbitrum Sepolia and Base Sepolia: setup and one ETH payment each.
//
// The test networks' build has no provider for sites, so no screen asks for the messages: the
// wallet's own request and reply code makes them here (flat-phone.ts, signer-request.ts), and the
// Safe on the copy accepts them. Each approval asserts that the phone's Safe is the wallet's.
//
// The panel reads the chain through a proxy that passes reads only, and any https request it
// makes fails the run, but for those to Safe's service and for prices, which get no answer
// (keepLocal). Run with npm run flat:testnets:phone, for all three or the chain IDs given after --.
// FLAT_TESTNETS_VERBOSE=1 shows the relayer.
import assert from 'node:assert/strict'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect } from '@playwright/test'
import { getAddress, hashMessage, hashTypedData, hexToBytes, parseAbi, parseEther, parseEventLogs, toHex } from 'viem'
import { createServer } from 'vite'
import { buildLocalExtension, el, keepLocal, openSend, openSidePanel } from './flat-panel.mjs'
import { buildPhone, phoneCore } from './flat-phone-core.mjs'
import { relayProxies } from './flat-relay-proxies.mjs'
import { startTestnetCopy, startTestnetRelayer } from './flat-testnet-local.mjs'

const PASSWORD = 'disposable local test'
/** Anvil's gas price is far above the networks', so more than a relayer gives there. */
const FIRST_ETH = parseEther('0.05')
const FIRST_USDC = 2_000_000n
const PAYMENT = parseEther('0.0001')
/** More blocks than any network's outcome needs to be final (src/lib/flat-chain-params.ts). */
const FINAL = 3_001
const NETWORKS = { 11155111: 'Sepolia', 421614: 'Arbitrum Sepolia', 84532: 'Base Sepolia' }
const SAFE = parseAbi(['function getOwners() view returns (address[])', 'function nonce() view returns (uint256)',
  'function isValidSignature(bytes32,bytes) view returns (bytes4)', 'event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)'])
const to = getAddress('0x2222222222222222222222222222222222222222')
const core = buildPhone(true)

/** A site's messages on the wallet's network. `vote`: the bytes of a payment's request, which name
 * the wallet as the phone knows it. */
async function messages(phone, client, chain, safe, owner, vote) {
  const loader = await createServer({ mode: 'development', appType: 'custom', logLevel: 'error',
    server: { middlewareMode: true, hmr: false, watch: null }, optimizeDeps: { noDiscovery: true } })
  try {
    const load = path => loader.ssrLoadModule(path)
    const { phoneVoteRequest, voteEnvelope } = await load('/src/lib/flat-phone.ts')
    const { checkReply } = await load('/src/lib/signer-request.ts')
    const { flatSiteMessage } = await load('/src/lib/flat-dapps.ts')
    const { contractSignature } = await load('/src/lib/safe.ts')
    const { OWNER_ABI } = await load('/src/lib/flat-owner.ts')
    const { LEAN160_ID } = await load('/src/lib/flat-lean160.ts')
    const { directCore } = await load('/test/flat-helpers.ts')
    const { readRequest } = await load('/test/signer-phone.ts')
    const { genesis: manager, row, stamp: registration } = readRequest('0x' + vote, '0x')
    const { key } = await client.readContract({ address: owner, functionName: 'rowAt', args: [row], abi: OWNER_ABI })
    // the wallet's record of the phone's key, with its type as the row on chain has it
    const keys = { manager, publicKey: key.material, ...(key.profile === LEAN160_ID ? { type: 'leanSphincs160' } : {}) }
    const site = 'https://example.com'
    const typed = {
      domain: { name: 'Example', chainId: chain }, primaryType: 'Login',
      types: { EIP712Domain: [{ name: 'name', type: 'string' }, { name: 'chainId', type: 'uint256' }], Login: [{ name: 'text', type: 'string' }] },
      message: { text: 'Log in' },
    }
    for (const [method, params, expected] of [
      ['personal_sign', [toHex('Log in to example.com'), safe], hashMessage('Log in to example.com')],
      ['eth_signTypedData_v4', [safe, JSON.stringify(typed)], hashTypedData(typed)],
    ]) {
      const { hash } = flatSiteMessage({ safe, owner }, chain, method, params)
      assert.equal(hash, expected)
      const request = phoneVoteRequest(keys, { chain, owner, safe, registration }, { method, params }, site)
      const { proofs: [{ proof }] } = await checkReply(directCore(), request, phone.answer(hexToBytes(request.bytes)))
      assert.equal(phone.safe(), safe)
      const signature = contractSignature(owner, voteEnvelope(DEVICE, hash, proof))
      const valid = hash => client.readContract({ address: safe, abi: SAFE, functionName: 'isValidSignature', args: [hash, signature] })
      assert.equal(await valid(hash), '0x1626ba7e')
      await assert.rejects(valid(hashMessage('something else')))
    }
  } finally {
    await loader.close()
  }
}

async function run(chain) {
  const name = NETWORKS[chain]
  const full = chain === 11155111
  const dir = mkdtempSync(join(tmpdir(), 'flat-testnets-phone-'))
  let copy, relayer, proxies, browser, panel
  try {
    copy = await startTestnetCopy(chain)
    const { client, usdc } = copy
    relayer = await startTestnetRelayer(copy, chain, dir, { FIRST_ETH_WEI: FIRST_ETH })
    proxies = await relayProxies(copy.url, relayer.url)
    const { posts, plan, failures } = proxies
    const sent = path => posts.filter(p => p.path === path)
    const out = join(dir, 'package')
    // the other networks' RPCs are a closed port, so nothing reaches a public endpoint
    buildLocalExtension(out, { wallet: true, rpc: '', relayer: proxies.relay, env: {
      VITE_FLAT_NETWORKS: 'testnets',
      ...Object.fromEntries(Object.keys(NETWORKS).map(id => [`VITE_FLAT_RPC_${id}`, Number(id) === chain ? proxies.rpc : 'http://127.0.0.1:9'])),
    } })
    ;({ browser, panel } = await openSidePanel(join(dir, 'profile'), out))
    await keepLocal(panel, failures)
    const phone = await phoneCore(join(dir, 'phone'), () => panel, core)
    const set = (id, text) => panel.eval(`${el(id)}.value = ${JSON.stringify(text)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
    const hold = async id => {
      await panel.until(`${el(id)} && !${el(id)}.disabled`, id, 90_000)
      await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
    }

    await panel.until(el('welcome-create') + ' !== null', 'welcome')
    await panel.eval("location.hash = '#/setup/device/phone'")
    await panel.until(el('password-new') + ' !== null', 'fresh vault')
    for (const id of ['password-new', 'password-again']) await set(id, PASSWORD)
    await panel.click('password-set')
    await panel.until(el('network-choice') + ' !== null', 'network choice', 90_000)
    await panel.eval(`document.querySelector('[data-testid="network-option"][data-chain="${chain}"]').click()`)
    await panel.click('network-continue')
    await phone.pair()
    await panel.until(el('wallet-confirm') + ' !== null', 'review', 90_000)
    assert.equal(await panel.eval(el('setup-network') + '.textContent'), `${name} · Test funds only`)
    const safe = getAddress(await panel.eval(el('wallet-safe') + '.dataset.value'))
    const owner = getAddress(await panel.eval(el('wallet-owner') + '.dataset.value'))
    assert.equal(await client.getCode({ address: safe }), undefined)
    await hold('wallet-confirm')
    /** The phone approves what the panel asks for, for the Safe it derived from its own key. */
    const approve = async () => {
      const request = await phone.approve()
      assert.equal(phone.safe(), safe)
      return request
    }
    await approve()
    await panel.until(el('ready-over-done') + ' !== null', 'wallet ready', 90_000)
    await panel.click('ready-over-done')
    await panel.until(`${el('safe')} !== null && ${el('ready-over')} === null`, 'home')
    const [setup] = sent('/flat/setup')
    assert.equal(setup.json.safe, safe)
    assert.equal(JSON.parse(setup.body).chainId, chain)
    assert.deepEqual(await client.readContract({ address: safe, abi: SAFE, functionName: 'getOwners' }), [owner])
    console.log(`${name}: setup passed, and the phone derived the wallet's Safe, ${safe}.`)

    const eth = address => client.getBalance({ address, blockTag: 'latest' })
    const tokens = address => client.readContract({ address: usdc, abi: parseAbi(['function balanceOf(address) view returns (uint256)']), functionName: 'balanceOf', args: [address] })
    const nonce = () => client.readContract({ address: safe, abi: SAFE, functionName: 'nonce' })
    assert.equal(await eth(safe), FIRST_ETH)
    assert.equal(await tokens(safe), FIRST_USDC)
    async function review(amount, asset) {
      await panel.eval("location.hash = '#/'")
      await openSend(panel, asset)
      await set('to-input', to)
      await set('amount-input', amount)
      await panel.click('review')
      await panel.until(el('hold-send') + ' !== null', 'payment review', 90_000)
      assert.equal(await panel.eval(el('review-network') + '.dataset.chain'), String(chain))
      assert.equal(await panel.eval(el('signing-key') + '.textContent'), 'The payment key on your phone')
    }
    /** Waits until the outcome is in a block, then final, and returns the fee the Safe paid for it. */
    let last
    async function outcome(status) {
      let id
      await expect.poll(async () => {
        id = sent('/transactions').at(-1)?.json?.id
        return !!id && id !== last && (await client.getLogs({ address: safe, event: SAFE.at(-1), args: { txHash: id }, fromBlock: 0n })).length
      }, { message: 'the relayer’s transaction', timeout: 90_000 }).toBe(1)
      last = id
      await client.request({ method: 'anvil_mine', params: [toHex(FINAL)] })
      await panel.until(`${el('done')}?.dataset.status === ${JSON.stringify(status)}`, status, 90_000)
      const receipt = await client.getTransactionReceipt({ hash: await panel.eval(el('done') + '.dataset.hash') })
      assert.equal(getAddress(receipt.from), relayer.senderAccount)
      const [event, ...others] = parseEventLogs({ abi: SAFE, eventName: 'ExecutionSuccess', logs: receipt.logs.filter(l => getAddress(l.address) === safe) })
      assert.equal(others.length, 0)
      assert.equal(event.args.txHash, id)
      assert.ok(event.args.payment > 0n)
      return event.args.payment
    }

    const before = await eth(to)
    await review('0.0001')
    await hold('hold-send')
    const vote = await approve()
    let fees = await outcome('paid')
    assert.equal(await eth(to), before + PAYMENT)
    assert.equal(await eth(relayer.feeAccount), fees)
    assert.equal(await eth(safe), FIRST_ETH - PAYMENT - fees)
    assert.equal(await nonce(), 1n)
    console.log(`${name}: a payment with the relayer’s fee passed.`)

    if (full) {
      const had = await tokens(to)
      await review('0.5', usdc)
      await hold('hold-send')
      await approve()
      fees += await outcome('paid')
      assert.equal(await tokens(to), had + 500_000n)
      assert.equal(await tokens(safe), FIRST_USDC - 500_000n)
      console.log(`${name}: a USDC payment passed.`)

      plan.set('/transactions', 'drop')
      await review('0.0002')
      await hold('hold-send')
      await approve()
      await panel.until(el('review-cancel') + ' !== null', 'pending payment', 90_000)
      // after a relayer's 503 the wallet sends it nothing for 30 s (src/lib/flat-relay.ts)
      await new Promise(resolve => setTimeout(resolve, 31_000))
      await panel.click('review-cancel')
      await hold('hold-cancel')
      await approve()
      assert.match(phone.warnings(), /already approved something else/)
      fees += await outcome('cancelled')
      assert.equal(await eth(to), before + PAYMENT)
      assert.equal(await eth(relayer.feeAccount), fees)
      assert.equal(await eth(safe), FIRST_ETH - PAYMENT - fees)
      assert.equal(await nonce(), 3n)
      console.log(`${name}: a cancellation passed.`)

      await messages(phone, client, chain, safe, owner, vote)
      console.log(`${name}: a site’s text and typed messages passed, without a screen.`)
    }
    assert.equal(sent('/flat/setup').length, 1)
    assert.deepEqual(panel.problems, [])
    assert.deepEqual(failures, [])
  } catch (e) {
    // what the relayer took or refused, without the signed bytes
    console.error(proxies?.posts.slice(-3).map(p => [p.path, p.status, p.json?.error ?? p.json?.status]))
    if (panel) console.error(panel.problems, proxies?.failures, await panel.eval('document.body.innerText.slice(0, 1500)').catch(() => 'closed'))
    throw e
  } finally {
    panel?.close()
    await browser?.close()
    await proxies?.close()
    await relayer?.stop()
    copy?.proc.kill()
    rmSync(dir, { recursive: true, force: true })
  }
}

const only = process.argv.slice(2).map(Number)
for (const chain of [11155111, 421614, 84532]) if (!only.length || only.includes(chain)) await run(chain)

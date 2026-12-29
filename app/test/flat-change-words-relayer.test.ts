// New recovery words through the relayer itself, on copies of the test networks (flat-testnet-local.mjs):
// all three in one flow, where one can't be reached at first and someone else lands half of another's
// change. Afterwards the relayer takes requests that the new words signed. Skipped unless RELAYER_DIR
// names a relayer checkout and the contracts are compiled.
import { existsSync, mkdtempSync, rmSync } from 'node:fs'
import { type Server, createServer } from 'node:http'
import type { AddressInfo } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { type Address, type Hex, hexToBytes, isAddressEqual, parseEther, parseTransaction, toHex } from 'viem'
import { afterAll, beforeAll, describe, expect, it, onTestFinished, vi } from 'vitest'
import { startTestnetCopy, startTestnetRelayer } from '../scripts/flat-testnet-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { SAFE } from '../src/lib/derivation'
import { addDevice, inviteDevice, joinWallet, readAnswer } from '../src/lib/flat-device-join'
import { removeDevice, walletDevices } from '../src/lib/flat-devices'
import { findWallets, wordsKeys } from '../src/lib/flat-find'
import { OWNER_ABI, WORDS_ROW, connectFlat, readFlat, selectFlatNetwork, setupFlat, stored } from '../src/lib/flat-owner'
import { forgetHeldRefusals } from '../src/lib/flat-relay'
import { connectAll, makeWords, readWords, sendWords, signWords, takeNewWords, takeOldWords, unfinishedWords } from '../src/lib/flat-words'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, batchCalls, safeTx } from '../src/lib/safe'
import { wordPrompts } from '../src/lib/words-ask'
import { directCore, freshDb, wasm } from './flat-helpers'
import { key160 } from './signer-phone'

const [BASE, ARBITRUM, SEPOLIA] = [84532, 421614, 11155111]
const built = existsSync(new URL('../../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json', import.meta.url))
const quiet = () => {}
type Copy = Awaited<ReturnType<typeof startTestnetCopy>>

describe.skipIf(!process.env.RELAYER_DIR || !built)('new recovery words, through the relayer', () => {
  const copies = new Map<number, Copy>()
  let relay: Awaited<ReturnType<typeof startTestnetRelayer>>
  let rpc: Server
  let dir: string
  /** the next change on Base Sepolia finds its first half already landed */
  let race = false
  const asked: { path: string; body: Record<string, any> }[] = []

  beforeAll(async () => {
    dir = mkdtempSync(join(tmpdir(), 'flat-words-'))
    for (const chain of [BASE, ARBITRUM, SEPOLIA]) copies.set(chain, await startTestnetCopy(chain))
    const base = copies.get(BASE)!
    const [account] = await base.client.getAddresses()
    // between the relayer and Base Sepolia: a stranger who sees its transactions first
    rpc = createServer(async (req, res) => {
      let body = ''
      for await (const chunk of req) body += chunk
      for (const { method, params } of [JSON.parse(body)].flat()) if (race && method === 'eth_sendRawTransaction') {
        const { to, data } = parseTransaction(params[0] as Hex)
        if (!to || !isAddressEqual(to, MULTISEND.address)) continue
        race = false
        const [half] = batchCalls(safeTx({ to, data: data!, operation: 1, nonce: 0n }))!
        const hash = await base.client.sendTransaction({ chain: null, account, to: half.to, data: half.data })
        expect((await base.client.waitForTransactionReceipt({ hash })).status).toBe('success')
      }
      const answer = await fetch(base.url, { method: 'POST', headers: { 'content-type': 'application/json' }, body })
      res.writeHead(answer.status, { 'content-type': 'application/json' }).end(await answer.text())
    })
    await new Promise<void>(ready => rpc.listen(0, '127.0.0.1', ready))
    const others = [ARBITRUM, SEPOLIA].map(chain => [chain, copies.get(chain)!] as const)
    relay = await startTestnetRelayer({
      ...base, url: `http://127.0.0.1:${(rpc.address() as AddressInfo).port}`,
      relayerEnv: Object.assign({}, base.relayerEnv, ...others.map(([, c]) => c.relayerEnv), Object.fromEntries(others.map(([chain, c]) => [`RELAYER_RPC_${chain}`, c.url])),
        // its list of signers starts where the real networks have the contracts
        Object.fromEntries([...copies.keys()].map(chain => [`RELAYER_SIGNERS_FROM_${chain}`, '0']))),
    }, BASE, dir, { SETUPS_PER_DAY: 20 })
    for (const [, copy] of others) for (const address of [relay.setupAccount, relay.senderAccount])
      await copy.client.request({ method: 'anvil_setBalance' as never, params: [address, toHex(parseEther('100'))] as never })
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', relay.url)
    for (const [chain, copy] of copies) vi.stubEnv(`VITE_FLAT_RPC_${chain}`, copy.url)
    selectFlatNetwork(BASE)
    const real = globalThis.fetch
    vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const path = String(input).startsWith(relay.url) ? String(input).slice(relay.url.length) : ''
      if (path.startsWith('/flat/')) asked.push({ path, body: JSON.parse(String(init!.body)) })
      return real(input, init)
    })
  }, 300_000)
  afterAll(async () => {
    vi.restoreAllMocks()
    vi.unstubAllEnvs()
    await relay?.stop()
    rpc?.close()
    for (const { proc } of copies.values()) proc.kill()
    if (dir) rmSync(dir, { recursive: true, force: true })
  })

  async function browser() {
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? quiet) as never }
    const { db } = await freshDb()
    onTestFinished(() => db.close())
    return { env: { db, core: directCore() }, manager }
  }
  const materials = (chain: number, owner: Address) => Promise.all([0n, WORDS_ROW].map(async row =>
    (await copies.get(chain)!.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })).key.material))

  it('reach every network, also one that was down, and manage the wallet there', async () => {
    const { env, manager } = await browser()
    const { owner, safe } = await setupFlat(env, manager, await connectFlat())
    const first = await stored(env.db) as { managerSeed: Hex; manager: Hex }
    const old = (await manager.call<string[]>('managerWords', { seed: hexToBytes(first.managerSeed) })).join(' ')

    // Arbitrum Sepolia's endpoint is down; Base Sepolia's first half is landed by someone else.
    vi.stubEnv(`VITE_FLAT_RPC_${ARBITRUM}`, 'http://127.0.0.1:9')
    race = true
    const read = await readWords(env, await connectAll(env.db))
    expect(read.networks.map(n => [n.chain, n.state])).toEqual([[BASE, 'old'], [ARBITRUM, undefined], [SEPOLIA, 'absent']])
    const next = await makeWords(manager)
    await signWords(env, manager, read, { old: await takeOldWords(manager, read, old), next: next.seed }, quiet)
    const sent = await sendWords(env, await connectAll(env.db), quiet)
    expect(sent.map(n => [n.chain, n.state])).toEqual([[BASE, 'new'], [ARBITRUM, undefined], [SEPOLIA, 'new']])
    expect(race).toBe(false)
    const root = wasm.FlatManagerKey.from_seed_versioned(next.seed, SAFE)
    const keys = [toHex(root.public_key()), key160(wasm, next.seed).public]
    for (const chain of [BASE, SEPOLIA]) expect(await materials(chain, owner)).toEqual(keys)
    expect(asked.filter(a => a.path === '/flat/words').map(a => [a.body.chainId, a.body.manager, a.body.next])).toEqual([[BASE, first.manager, keys[0]], [SEPOLIA, first.manager, keys[0]]])
    expect(await unfinishedWords(env.db)).toEqual([ARBITRUM])
    expect(await stored(env.db)).toMatchObject({ manager: first.manager, forgot: true })

    // Back again, it shows what is missing there: only the first words can sign for it.
    vi.stubEnv(`VITE_FLAT_RPC_${ARBITRUM}`, copies.get(ARBITRUM)!.url)
    const late = await readWords(env, await connectAll(env.db))
    expect(late.networks.map(({ key: _, others: _others, ...n }) => n)).toEqual([{ chain: BASE, state: 'new', first: false }, { chain: ARBITRUM, state: 'absent', first: true }, { chain: SEPOLIA, state: 'new', first: false }])
    await signWords(env, manager, late, { old: await takeOldWords(manager, late, old), next: await takeNewWords(manager, late, next.words.join(' ')) }, quiet)
    expect((await sendWords(env, await connectAll(env.db), quiet)).map(n => n.state)).toEqual(['new', 'new', 'new'])
    expect(await materials(ARBITRUM, owner)).toEqual(keys)
    expect(await unfinishedWords(env.db)).toBeUndefined()

    // The relayer still knows the wallet by its first key and takes what the new words sign.
    const local = await connectFlat()
    expect(await readFlat(env, local)).toMatchObject({ owner, safe })
    let typed = 0
    wordPrompts.set(env.db, async ask => { typed++; await ask.take(next.words.join(' ')) })
    const second = await browser()
    const code = await inviteDevice(env, local)
    await addDevice(env, manager, local, code, await readAnswer(env, local, code, (await joinWallet(second.env, local, code)).answer))
    const devices = (await walletDevices(env, local)).devices
    expect(devices.map(d => d.block)).toEqual([0, 1])
    // six /flat requests a minute from one address
    if (asked.length >= 6) { await new Promise(done => setTimeout(done, 61_000)); forgetHeldRefusals() }
    await removeDevice(env, manager, local, devices[1])
    expect((await walletDevices(env, local)).devices.map(d => d.block)).toEqual([0])
    expect(typed).toBe(2)

    // The new words find it, also where only the change made its signer.
    const words = await wordsKeys(manager, next.seed)
    await vi.waitFor(async () => {
      const found = await Promise.all([BASE, SEPOLIA].map(async chain => findWallets(await connectFlat(chain), words)))
      expect(found.map(f => f.wallets.map(w => [w.owner, w.state, w.pays]))).toEqual([[[owner, 'live', true]], [[owner, 'unfinished', true]]])
    }, { timeout: 60_000, interval: 2_000 })
  }, 400_000)
})

// The app's own code on the live test networks, through a relayer of one's own
// (scripts/flat-live-relayer.mjs, whose state file FLAT_LIVE_STATE names). Run by hand, never in CI:
// it spends test ETH, and sends back what its Safes have left. On each network a wallet, a second
// device that joins, a payment by each, the count of the wallet's keys against those the app knows,
// and the second device's removal. The last wallet then changes its words on all three networks, is
// found by the new ones, pays, and takes a third device by words typed.
import { readFileSync } from 'node:fs'
import { type Address, formatEther, hexToBytes } from 'viem'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { flatManagerOps } from '../src/core/ops'
import { addDevice, checkJoin, inviteDevice, joinWallet, readAnswer } from '../src/lib/flat-device-join'
import { removeDevice, walletDevices } from '../src/lib/flat-devices'
import { findWallets, wordsKeys } from '../src/lib/flat-find'
import { intentTx } from '../src/lib/flat-intent'
import { flatNetworkName } from '../src/lib/flat-networks'
import { type Local, NotShownError, RemovedKeyError, connectFlat, flatPayment, readFlat, resumeFlatPayment, selectFlatNetwork, setupFlat, stored } from '../src/lib/flat-owner'
import { RelayError, RelaySlowError, STILL_PENDING, forgetHeldRefusals, quoteFlat } from '../src/lib/flat-relay'
import { connectAll, makeWords, readWords, sendWords, signWords, takeOldWords, unfinishedWords } from '../src/lib/flat-words'
import type { Core } from '../src/lib/keylog'
import { wordPrompts } from '../src/lib/words-ask'
import { directCore, freshDb, wasm } from './flat-helpers'

const STATE = process.env.FLAT_LIVE_STATE
const [SEPOLIA, ARBITRUM, BASE] = [11155111, 421614, 84532]
const quiet = () => {}
const sleep = (ms: number) => new Promise(done => setTimeout(done, ms))

describe.skipIf(!STATE)('the live test networks', () => {
  const { url, funder } = STATE ? JSON.parse(readFileSync(STATE, 'utf8')) as { url: string; funder: Address } : { url: '', funder: '0x' as Address }
  const say = (local: Local, what: string) => process.stderr.write(`LIVE ${new Date().toISOString().slice(11, 19)} ${flatNetworkName(local.chain)}: ${what}\n`)

  /** The next payment handed in is refused once, as an earlier relayer did where a network's gas price
   * fell between two of its reads. */
  let refuse = false
  let handedIn: string[] = []
  beforeAll(() => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', url)
    const real = globalThis.fetch
    vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      if (String(input) === url + '/transactions' && init?.method === 'POST') {
        handedIn.push(String(init.body))
        if (refuse) {
          refuse = false
          return Response.json({ error: 'it would fail: The fee cap (`maxFeePerGas` gwei) cannot be lower than the block base fee.' }, { status: 400 })
        }
      }
      return real(input, init)
    })
  })
  afterAll(() => { vi.restoreAllMocks(); vi.unstubAllEnvs() })

  async function browser() {
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? quiet) as never }
    const { db } = await freshDb()
    return { env: { db, core: directCore() }, manager }
  }
  type Browser = Awaited<ReturnType<typeof browser>>
  /** What a person does where the wallet says to wait, or that the endpoint trails: the same again. */
  async function patient<T>(what: string, go: () => Promise<T>): Promise<T> {
    for (let i = 0; ; i++) {
      try { return await go() } catch (e) {
        const wait = e instanceof RelaySlowError || (e instanceof RelayError ? e.retryAt !== undefined || e.status === 503 : e instanceof NotShownError || (e as Error).message === STILL_PENDING)
        if (!wait || i === 8) throw e
        process.stderr.write(`LIVE ${what}, asked again after: ${(e as Error).message}\n`)
        await sleep(Math.max(5_000, ((e as RelayError).retryAt ?? 0) - Date.now()))
        forgetHeldRefusals()
      }
    }
  }
  /** A payment to the test account; without `value`, all but its fee. */
  async function pay(b: Browser, local: Local, value?: bigint) {
    const at = await readFlat(b.env, local)
    const intent = (v: bigint) => ({ kind: 'eth' as const, nonce: at.nonce, to: funder, value: v })
    const quote = (v: bigint) => patient('a quote', () => quoteFlat(local.chain, at, intentTx(intent(v), at.safe))) as Promise<NonNullable<Awaited<ReturnType<typeof quoteFlat>>>>
    const sends = value ?? at.balance - (await quote(1n)).total * 3n / 2n
    // Refused or not seen in time, the payment is still signed here: the same bytes go out again.
    const receipt = await flatPayment(b.env, local, intent(sends), quiet, await quote(sends), undefined, at).catch(async e => {
      for (let i = 0; ; i++) {
        if (i === 6 || !(e instanceof RelayError || e instanceof RelaySlowError || (e as Error).message === STILL_PENDING)) throw e
        process.stderr.write(`LIVE a payment is handed in again after: ${(e as Error).message}\n`)
        await sleep(10_000)
        forgetHeldRefusals()
        try { return await resumeFlatPayment(b.env, local) } catch (again) { e = again }
      }
    })
    expect(receipt.status).toBe('success')
    say(local, `paid ${formatEther(sends)} ETH from ${at.row === undefined ? 'the first device' : `the device at ${at.row}`}, ${receipt.gasUsed} gas, ${receipt.transactionHash}`)
  }
  const keys = async (b: Browser, local: Local) => {
    const { devices, others } = await patient('the list of devices', () => walletDevices(b.env, local))
    return { blocks: devices.map(d => d.block).sort(), ...others }
  }
  const join = async (a: Browser, b: Browser, local: Local) => {
    const code = await inviteDevice(a.env, local)
    const answer = await readAnswer(a.env, local, code, (await joinWallet(b.env, local, code)).answer)
    await patient('a further device', () => addDevice(a.env, a.manager, local, code, answer))
    await vi.waitFor(async () => expect(await checkJoin(b.env, local)).toBe('joined'), { timeout: 60_000, interval: 3_000 })
  }

  async function wallet(chain: number) {
    selectFlatNetwork(chain)
    const local = await connectFlat()
    const [a, b] = [await browser(), await browser()]
    const made = await patient('the setup', () => setupFlat(a.env, a.manager, local))
    say(local, `made the wallet ${made.safe}, its signer ${made.owner}`)
    expect(await keys(a, local)).toEqual({ blocks: [0], guardian: false, unknown: 0 })
    await join(a, b, local)
    expect(await keys(a, local)).toEqual({ blocks: [0, 1], guardian: false, unknown: 0 })
    say(local, 'a second device joined; the contract counts the keys that the app knows')
    await pay(b, local, 1n)
    await pay(a, local, 1n)
    const second = (await walletDevices(a.env, local)).devices.find(d => !d.mine)!
    await patient('the removal', () => removeDevice(a.env, a.manager, local, second))
    expect(await keys(a, local)).toEqual({ blocks: [0], guardian: false, unknown: 0 })
    await expect(readFlat(b.env, local)).rejects.toThrow(RemovedKeyError)
    say(local, 'the second device is removed, and says so')
    return { a, local, made }
  }

  it.each([SEPOLIA, ARBITRUM])('makes a wallet, adds and removes a device, and pays, on %s', async chain => {
    const { a, local } = await wallet(chain)
    refuse = true
    handedIn = []
    await pay(a, local)
    // refused, then the same signed bytes again
    expect(refuse).toBe(false)
    expect(handedIn).toHaveLength(2)
    expect(handedIn[1]).toBe(handedIn[0])
  }, 900_000)

  it('changes a wallet’s words on all of them', async () => {
    const { a, local, made: { owner, safe } } = await wallet(BASE)
    const first = await stored(a.env.db) as { managerSeed: `0x${string}` }
    const was = hexToBytes(first.managerSeed)
    const old = (await a.manager.call<string[]>('managerWords', { seed: was })).join(' ')
    const read = await readWords(a.env, await connectAll(a.env.db))
    expect(read.networks.map(n => [n.chain, n.state])).toEqual([[BASE, 'old'], [ARBITRUM, 'absent'], [SEPOLIA, 'absent']])
    const next = await makeWords(a.manager)
    await signWords(a.env, a.manager, read, { old: await takeOldWords(a.manager, read, old), next: next.seed }, quiet)
    let sent = await sendWords(a.env, await connectAll(a.env.db), label => say(local, label))
    for (let i = 0; i < 6 && sent.some(n => n.state !== 'new'); i++) {
      process.stderr.write(`LIVE the change goes on after: ${sent.flatMap(n => n.error ?? []).join(' ')}\n`)
      await sleep(30_000)
      forgetHeldRefusals()
      sent = await sendWords(a.env, await connectAll(a.env.db), label => say(local, label))
    }
    // What was signed once was enough, and nothing else has a key on any network.
    expect(sent.map(n => [n.state, n.others])).toEqual(sent.map(() => ['new', { guardian: false, unknown: 0 }]))
    expect(await unfinishedWords(a.env.db)).toBeUndefined()
    expect(await stored(a.env.db)).toMatchObject({ forgot: true })
    expect(await keys(a, local)).toEqual({ blocks: [0], guardian: false, unknown: 0 })
    say(local, `the new words manage ${owner} on all three networks`)

    // Another device needs the new words, typed.
    wordPrompts.set(a.env.db, async ask => { await ask.take(next.words.join(' ')) })
    await join(a, await browser(), local)
    expect(await keys(a, local)).toEqual({ blocks: [0, 1], guardian: false, unknown: 0 })

    // The new words find it everywhere, the old ones say that they manage it no more.
    const states = async (seed: Uint8Array) => {
      const words = await wordsKeys(a.manager, seed)
      return Promise.all([BASE, ARBITRUM, SEPOLIA].map(async chain => (await findWallets(await connectFlat(chain), words)).wallets.map(w => [w.owner, w.safe, w.state, w.pays, w.unknown])))
    }
    await vi.waitFor(async () => expect(await states(next.seed)).toEqual([
      [[owner, safe, 'live', true, 0]], [[owner, safe, 'unfinished', true, 0]], [[owner, safe, 'unfinished', true, 0]],
    ]), { timeout: 240_000, interval: 10_000 })
    expect(await states(was)).toEqual([BASE, ARBITRUM, SEPOLIA].map(() => [[owner, safe, 'manager', false, 0]]))
    say(local, 'found by the new words on all three networks, and by the old ones as no longer theirs')
    await pay(a, local)
  }, 1_500_000)
})

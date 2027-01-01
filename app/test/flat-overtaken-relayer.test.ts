// Someone else sends parts of a setup before the relayer's batch (flat-overtaken.test.ts), here with
// the relayer itself: a loopback Anvil with Base Sepolia's chain id and the code the wallet pins
// there (flat-testnet-local.mjs), and a relayer checkout's testnet mode on it. Between the two, an
// RPC of our own takes the calls out of the relayer's transaction and lands some of them first.
// Skipped unless RELAYER_DIR names a relayer checkout and the contracts are compiled.
import { existsSync, mkdtempSync, rmSync } from 'node:fs'
import { type Server, createServer } from 'node:http'
import type { AddressInfo } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { type Hex, decodeFunctionData, getAddress, isAddressEqual, parseAbi, parseTransaction, size, slice, zeroHash } from 'viem'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { startTestnetCopy, startTestnetRelayer } from '../scripts/flat-testnet-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all } from '../src/lib/db'
import { FLAT_DEPLOYER } from '../src/lib/flat-address'
import { DEVICE, OWNER_ABI, WORDS_ROW, connectFlat, readFlat, replaceFlatDevice, selectFlatNetwork, setupFlat } from '../src/lib/flat-owner'
import { ASKS_AGAIN } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { type Call, MULTISEND } from '../src/lib/safe'
import { SAFE_141 } from '../src/lib/solo'
import { directCore, freshDb, wasm } from './flat-helpers'

const CHAIN = 84532
const built = existsSync(new URL('../../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json', import.meta.url))

/** The calls of a MultiSend batch: per call, operation ‖ to ‖ value ‖ length ‖ data (safe.ts, multiSendData). */
function callsOf(batch: Hex): Call[] {
  const [packed] = decodeFunctionData({ abi: parseAbi(['function multiSend(bytes transactions) payable']), data: batch }).args
  const calls: Call[] = []
  for (let i = 0; i < size(packed);) {
    const end = i + 85 + Number(BigInt(slice(packed, i + 53, i + 85)))
    calls.push({ to: getAddress(slice(packed, i + 1, i + 21)), value: BigInt(slice(packed, i + 21, i + 53)), data: end === i + 85 ? '0x' : slice(packed, i + 85, end) })
    i = end
  }
  return calls
}

/** What a call of the relayer's batch does; undefined for one that isn't the wallet's (its gifts). */
function part({ to, data }: Call): string | undefined {
  if (isAddressEqual(to, FLAT_DEPLOYER)) return 'owner'
  if (isAddressEqual(to, SAFE_141.factory)) return 'safe'
  try {
    const { functionName, args } = decodeFunctionData({ abi: OWNER_ABI, data })
    if (functionName === 'retireGroup') return 'retire'
    if (functionName === 'edit') return args[1] === DEVICE ? 'device' : args[1] === WORDS_ROW ? 'words' : undefined
  } catch { /* another contract's */ }
}

describe.skipIf(!process.env.RELAYER_DIR || !built)('a setup that someone else overtakes, through the relayer', () => {
  let copy: Awaited<ReturnType<typeof startTestnetCopy>>
  let relay: Awaited<ReturnType<typeof startTestnetRelayer>>
  let rpc: Server
  let dir: string
  /** the parts that someone else lands before each transaction of the relayer, and what those had */
  let first: string[][] = []
  const batches: (string | undefined)[][] = []
  const asked: string[] = []
  let answers: (string | undefined)[] = []

  beforeAll(async () => {
    dir = mkdtempSync(join(tmpdir(), 'flat-overtaken-'))
    copy = await startTestnetCopy(CHAIN)
    const [account] = await copy.client.getAddresses()
    const land = async ({ to, data }: Call) => {
      const hash = await copy.client.sendTransaction({ chain: null, account, to, data })
      expect((await copy.client.waitForTransactionReceipt({ hash })).status).toBe('success')
    }
    rpc = createServer(async (req, res) => {
      let body = ''
      for await (const chunk of req) body += chunk
      for (const { method, params } of [JSON.parse(body)].flat()) if (method === 'eth_sendRawTransaction') {
        const { to, data } = parseTransaction(params[0] as Hex)
        if (!to || !isAddressEqual(to, MULTISEND.address)) continue
        const calls = callsOf(data!)
        batches.push(calls.map(part))
        for (const name of first.shift() ?? []) await land(calls.find(c => part(c) === name)!)
      }
      const answer = await fetch(copy.url, { method: 'POST', headers: { 'content-type': 'application/json' }, body })
      res.writeHead(answer.status, { 'content-type': 'application/json' }).end(await answer.text())
    })
    await new Promise<void>(ready => rpc.listen(0, '127.0.0.1', ready))
    relay = await startTestnetRelayer({ ...copy, url: `http://127.0.0.1:${(rpc.address() as AddressInfo).port}` }, CHAIN, dir, { SETUPS_PER_DAY: 20 })
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', relay.url)
    vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, copy.url)
    selectFlatNetwork(CHAIN)
    const real = globalThis.fetch
    vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const response = await real(input, init)
      if (String(input) !== relay.url + '/flat/setup') return response
      const text = await response.text()
      asked.push(String(init!.body))
      answers.push(JSON.parse(text).code)
      // a second in place of the relayer's 30
      return new Response(text, { status: response.status, headers: response.ok ? {} : { 'retry-after': '1' } })
    })
  }, 300_000)

  afterAll(async () => {
    vi.restoreAllMocks()
    vi.unstubAllEnvs()
    await relay?.stop()
    rpc?.close()
    copy?.proc.kill()
    if (dir) rmSync(dir, { recursive: true, force: true })
  })

  it('a new wallet and a device replacement end as usual, with the same signatures', async () => {
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as never }
    const env = { db: (await freshDb()).db, core: directCore() }
    const signed = async () => (await all<StatelessRecord>(env.db, 'stateless')).length
    const steps: string[] = []
    const local = await connectFlat()
    const stamp = async (owner: `0x${string}`, row: bigint) =>
      (await copy.client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })).stamp

    first = [['owner', 'device'], ['words']]
    const made = await setupFlat(env, manager, local, label => { steps.push(label) })
    expect(answers).toEqual(['setup_overtaken', 'setup_overtaken', undefined])
    expect(new Set(asked).size).toBe(1)
    expect(steps.filter(s => s === ASKS_AGAIN)).toHaveLength(2)
    expect(batches.map(b => b.filter(Boolean))).toEqual([['owner', 'safe', 'device', 'words'], ['safe', 'words'], ['safe']])
    expect(await signed()).toBe(4)
    expect(await stamp(made.owner, DEVICE)).toBe((await readFlat(env, local)).registration)
    expect(await stamp(made.owner, WORDS_ROW)).not.toBe(zeroHash)

    first = [['retire']]
    asked.length = answers.length = batches.length = 0
    const replaced = await replaceFlatDevice(env, manager, local, made)
    expect(answers).toEqual(['setup_overtaken', undefined])
    expect(new Set(asked).size).toBe(1)
    expect(batches).toEqual([['retire', 'device'], ['device']])
    expect(await signed()).toBe(7)
    expect(replaced.registration).not.toBe(made.registration)
    expect(await stamp(made.owner, DEVICE)).toBe(replaced.registration)
  }, 240_000)
})

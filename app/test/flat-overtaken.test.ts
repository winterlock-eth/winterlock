// A signed edit is open to anyone who sees it. Someone else sends parts of a sponsored setup or of a
// device replacement before the relayer's batch, which then fails: the wallet asks again with the
// same signatures and ends as if nothing had happened. On Anvil, with a stand-in for the relayer
// that sends only what is missing.
import { existsSync } from 'node:fs'
import { type Address, type Hex, encodeFunctionData, zeroHash } from 'viem'
import { afterEach, describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all } from '../src/lib/db'
import { FLAT_DEPLOYER, flatMember } from '../src/lib/flat-address'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import { DEVICE, FACTORY_ABI, OWNER_ABI, WORDS_ROW, connectFlat, readFlat, replaceFlatDevice, setupFlat } from '../src/lib/flat-owner'
import { ASKS_AGAIN } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { type Call, MULTISEND, multiSendData } from '../src/lib/safe'
import { SAFE_141, initializer, soloCreation } from '../src/lib/solo'
import { directCore, freshDb, wasm } from './flat-helpers'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
// The second scenario waits as on a test network, and Anvil isn't one of those with pinned code.
vi.mock('../src/lib/flat-networks', async orig => ({ ...await orig<typeof import('../src/lib/flat-networks')>(), checkTestnetCode: async () => {} }))
const built = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') || process.env.FLAT_OWNER_TESTS === '1'
const RELAY = 'http://127.0.0.1:9'

afterEach(() => {
  vi.restoreAllMocks()
  vi.unstubAllEnvs()
})

interface Setup {
  chainId: number; owner: Address; safe: Address; manager: Hex; device: Hex; deadline: string; grant: Hex; possession: Hex
  keyType?: 4; retire?: Hex; words?: { device: Hex; grant: Hex; possession: Hex }
}
/** The parts of a setup in their order, as the relayer's batch has them. */
function parts(s: Setup): Record<string, Call> {
  const creation = soloCreation(s.owner)
  const deadline = BigInt(s.deadline)
  const edit = (row: bigint, profile: Hex, material: Hex, rights: number, grant: Hex, possession: Hex): Call => ({
    to: s.owner, value: 0n, data: encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit',
      args: [0n, row, { profile, material, scope: s.safe, start: 0n, height: 0, rights }, { deadline, proof: grant }, possession, 0n],
    }),
  })
  return {
    owner: { to: FLAT_DEPLOYER, value: 0n, data: flatMember(s.manager).data },
    safe: { to: SAFE_141.factory, value: 0n, data: encodeFunctionData({
      abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
    }) },
    ...s.retire ? { retire: { to: s.owner, value: 0n, data: encodeFunctionData({
      abi: OWNER_ABI, functionName: 'retireGroup', args: [0n, 1n, { deadline, proof: s.retire }, 0n],
    }) } } : {},
    device: edit(DEVICE, s.keyType ? LEAN160_ID : manifest.profiles.leanSphincsF.id as Hex, s.device, 24, s.grant, s.possession),
    ...s.words ? { words: edit(WORDS_ROW, LEAN160_ID, s.words.device, 8, s.words.grant, s.words.possession) } : {},
  }
}

async function scene() {
  const { proc, url, client, account } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  vi.stubEnv('VITE_FLAT_RPC', url)
  vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
  const local = await connectFlat(url)
  const send = async ({ to, data }: Pick<Call, 'to' | 'data'>) => {
    const hash = await client.sendTransaction({ chain: null, account, to, data })
    expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    return hash
  }
  const asked: string[] = []
  /** what someone else sends first, at each request; what is done already */
  let first: string[][] = []
  const done = new Set<string>()
  /** told of a request that has nothing left to send, before its answer */
  let empty: (landing: () => Promise<void>) => Promise<void> = landing => landing()
  const fetch = globalThis.fetch
  vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
    if (String(input) !== RELAY + '/flat/setup') return fetch(input, init)
    asked.push(String(init!.body))
    const s = JSON.parse(asked.at(-1)!) as Setup
    const all = parts(s)
    const answer = (txHash: Hex | null) => Response.json({ chainId: s.chainId, owner: s.owner, safe: s.safe, device: s.device, txHash })
    const stranger = first.shift() ?? []
    const landing = async () => { for (const name of stranger) { await send(all[name]); done.add(name) } }
    const left = Object.keys(all).filter(name => !done.has(name) && !stranger.includes(name))
    if (!left.length) { await empty(landing); return answer(null) }
    await landing()
    if (stranger.length) return Response.json({ error: 'overtaken', code: 'setup_overtaken', chainId: s.chainId }, { status: 503 })
    const hash = await send({ to: MULTISEND.address, data: multiSendData(left.map(name => all[name])) })
    for (const name of left) done.add(name)
    return answer(hash)
  })
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as never }
  const env = { db: (await freshDb()).db, core: directCore() }
  const steps: string[] = []
  return {
    local, env, manager, asked, steps, step: (label: string) => { steps.push(label) },
    again: () => steps.filter(s => s === ASKS_AGAIN).length,
    signed: async () => (await all<StatelessRecord>(env.db, 'stateless')).length,
    overtake: (names: string[][], again: string[] = []) => { first = names; for (const n of again) done.delete(n); asked.length = steps.length = 0 },
    late: (f: typeof empty) => { empty = f },
    row: (owner: Address, row: bigint) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] }),
  }
}

describe.skipIf(!built)('a setup that someone else overtakes', () => {
  it('ends as usual, with the same signatures, whichever parts came first; so does a device replacement', async () => {
    const s = await scene()
    const { local, env, manager, step } = s
    s.overtake([['owner', 'device'], ['words']])
    const made = await setupFlat(env, manager, local, step)
    expect(s.asked).toHaveLength(3)
    expect(new Set(s.asked).size).toBe(1)
    expect(s.again()).toBe(2)
    expect(await readFlat(env, local)).toMatchObject({ owner: made.owner, safe: made.safe, registration: (await s.row(made.owner, DEVICE)).stamp })
    expect((await s.row(made.owner, WORDS_ROW)).stamp).not.toBe(zeroHash)
    // the manager's two grants, the device's and the words' key's possession
    expect(await s.signed()).toBe(4)

    // The old key was ended alone: the new one follows in the next batch.
    s.overtake([['retire']], ['device'])
    const replaced = await replaceFlatDevice(env, manager, local, made, step)
    expect([s.asked.length, new Set(s.asked).size, s.again()]).toEqual([2, 1, 1])
    expect(replaced.registration).not.toBe(made.registration)
    expect((await s.row(made.owner, DEVICE)).stamp).toBe(replaced.registration)
    expect(await s.signed()).toBe(7)
  }, 120_000)

  it('ends as usual where someone else did all of it, also at an endpoint that shows it later', async () => {
    const s = await scene()
    s.overtake([['owner', 'safe', 'device'], ['words']])
    s.late(async landing => { setTimeout(landing, 3_000) })
    const made = await setupFlat(s.env, s.manager, { ...s.local, testnet: true }, s.step)
    expect([s.asked.length, new Set(s.asked).size, s.again()]).toEqual([2, 1, 1])
    expect((await s.row(made.owner, WORDS_ROW)).stamp).not.toBe(zeroHash)
    expect(await s.signed()).toBe(4)
  }, 120_000)
})

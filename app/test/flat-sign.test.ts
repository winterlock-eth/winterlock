// A team Safe's payments from the flat wallet end to end without a public network (S6): a loopback
// Anvil with Sepolia's chain id and the code the wallet pins there (flat-testnet-local.mjs), a
// relayer checkout's testnet mode on it (RELAYER_DIR, flat-testnet-relayer.mjs: a relayer with POST
// /flat/grant), three wallets set up through it, each with its key for a 2-of-3 Safe of their three
// Winterlock signers, made in Safe's factory as a script makes one. A proposes 0.01 ETH, quoted with
// no signers named; one signature short it waits. B's confirmation, its answer lost once, goes again
// as the same bytes; B completes it and hands it in; it is paid, the refund too, and Activity lists
// it. Two proposals at one nonce: the first to complete wins and the other shows as replaced. A
// hand-in that never reached the relayer is made by Send. Skipped unless RELAYER_DIR names a relayer
// checkout with /flat/grant and the contracts are compiled.

import { type ChildProcess, spawn } from 'node:child_process'
import { existsSync, mkdtempSync, rmSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { type Address, type Hex, encodeFunctionData, getAddress, parseEther, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { stageTestnet } from '../scripts/flat-testnet-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { flatNetwork } from '../src/lib/account-networks'
import { NETWORKS_STAND_IN } from '../src/lib/chain'
import { type StatelessRecord, all } from '../src/lib/db'
import { readFlatActivity } from '../src/lib/flat-home'
import { FACTORY_ABI, connectFlat, selectFlatNetwork, setupFlat, teamVote } from '../src/lib/flat-owner'
import { collect } from '../src/lib/flows'
import type { Core } from '../src/lib/keylog'
import { addSafe } from '../src/lib/safe-list'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { TEAM_TEXTS, proposeTeam, queuedTx, reviewTeamTransfer, sendTeam, signTeam, teamStanding } from '../src/lib/team-send'
import { waitsForYou, walletJoin } from '../src/screens/wallet-team'
import { directCore, freshDb, wasm } from './flat-helpers'

const CHAIN = 11155111
const RELAYER_DIR = process.env.RELAYER_DIR
const built = existsSync(new URL('../../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json', import.meta.url))

async function freePort() {
  const s = createServer().listen(0, '127.0.0.1')
  await new Promise((r) => s.once('listening', r))
  const { port } = s.address() as { port: number }
  await new Promise((r) => s.close(r))
  return port
}

/** A process's stdout until a line matches `ready`. */
async function until(proc: ChildProcess, ready: RegExp, what: string) {
  const lines = createInterface({ input: proc.stdout! })
  for await (const line of lines) {
    const m = ready.exec(line)
    if (m) {
      proc.stdout!.resume()
      return m
    }
  }
  throw new Error(`${what} stopped before it was ready`)
}

type Wallet = { env: { db: IDBDatabase; core: Core }; manager: Core & { end(): void }; owner: Address; safe: Address }
const none = () => {}

/** The next fetch whose URL matches `path` and that `when` picks: its request reaches the relayer
 * and its answer is lost (`after`), or it never leaves (before). */
function loseOnce(path: RegExp, when: 'before' | 'after') {
  const real = globalThis.fetch
  const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
    const url = String(input instanceof Request ? input.url : input)
    if (!path.test(url) || init?.method !== 'POST') return real(input, init)
    spy.mockRestore()
    if (when === 'after') await real(input, init)
    throw new TypeError('fetch failed')
  })
  return spy
}

describe.skipIf(!RELAYER_DIR || !built)('a team Safe’s payment from the flat wallet: propose, sign, hand in, follow to paid, through the relayer on a copy of Sepolia', () => {
  let anvil: ChildProcess
  let relayer: ChildProcess
  let dir: string
  let client: Awaited<ReturnType<typeof stageTestnet>>['client']
  let a: Wallet
  let b: Wallet
  let c: Wallet
  let team: Address
  let fee: Address
  const to = getAddress(toHex(0xbeef, { size: 20 }))
  let first: Hex

  async function wallet(): Promise<Wallet> {
    const session = flatManagerOps(wasm)
    const manager = { call: async (method: string, args: unknown, progress?: unknown) => (session as any)[method](args, progress ?? (() => {})), end: () => {} } as Core & { end(): void }
    const env = { db: (await freshDb()).db, core: directCore() }
    // Safe's service would be asked on Sepolia: not from a test
    await setServiceOn(env.db, SAFE_SERVICE_ID, false)
    const set = await setupFlat(env, manager, await connectFlat())
    await addSafe(env.db, CHAIN, set.safe, true)
    return { env, manager, owner: set.owner, safe: set.safe }
  }

  /** Mines past the chain's finality, so a block counts as final. */
  const finalize = () => client.transport.request({ method: 'anvil_mine', params: [toHex(200)] })

  beforeAll(async () => {
    dir = mkdtempSync(join(tmpdir(), 'flat-sign-'))
    // Anvil 1.10 runs a later hardfork than Sepolia's unless told (#313)
    anvil = spawn(join(process.env.HOME!, '.foundry/bin/anvil'), ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(CHAIN), '--hardfork', 'prague'], { stdio: ['ignore', 'pipe', 'inherit'] })
    const [, at] = await until(anvil, /^Listening on (127\.0\.0\.1:\d+)/, 'Anvil')
    const rpc = `http://${at}`
    const chain = await stageTestnet(rpc, CHAIN)
    client = chain.client
    fee = getAddress(toHex(crypto.getRandomValues(new Uint8Array(20))))
    const keys = { sender: generatePrivateKey(), setup: generatePrivateKey() }
    for (const k of [keys.sender, keys.setup])
      await client.transport.request({ method: 'anvil_setBalance', params: [privateKeyToAccount(k).address, toHex(parseEther('100'))] })
    await chain.giveUsdc(privateKeyToAccount(keys.setup).address, 100_000_000n)
    const port = await freePort()
    relayer = spawn(process.execPath, ['scripts/flat-testnet-relayer.mjs'], {
      stdio: ['ignore', 'pipe', 'inherit'],
      env: {
        ...Object.fromEntries(Object.entries(process.env).filter(([k]) => !k.startsWith('RELAYER_') && !k.startsWith('VITE_'))),
        RELAYER_DIR, RELAYER_MODE: 'testnet', RELAYER_ENV_FILE: join(dir, 'no-env-file'), RELAYER_HOST: '127.0.0.1',
        RELAYER_PORT: String(port), RELAYER_DB: join(dir, 'relayer.sqlite'), [`RELAYER_RPC_${CHAIN}`]: rpc,
        RELAYER_SENDER_KEY: keys.sender, RELAYER_SETUP_KEY: keys.setup, RELAYER_FEE_ACCOUNT: fee,
        [`RELAYER_SETUPS_PER_DAY_${CHAIN}`]: '20', [`RELAYER_FIRST_BALANCES_PER_DAY_${CHAIN}`]: '10',
        [`RELAYER_FIRST_ETH_WEI_${CHAIN}`]: String(parseEther('0.01')), [`RELAYER_FIRST_ETH_PER_DAY_${CHAIN}`]: '10',
        ...chain.relayerEnv,
      },
    })
    await until(relayer, /^relayer on http:\/\/127\.0\.0\.1:/, 'The relayer')
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', `http://127.0.0.1:${port}`)
    vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, rpc)
    selectFlatNetwork(CHAIN)
    flatNetwork(CHAIN, rpc)
    a = await wallet()
    b = await wallet()
    c = await wallet()

    // their three signers, 2 of 3, from Safe's factory as a script makes it
    const [sender] = await client.getAddresses()
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const made = { singleton: SAFE_141.singletonL2, owners: [a.owner, b.owner, c.owner], threshold: 2, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: '12' }
    const sent = await client.sendTransaction({ chain: null, account: sender, to: SAFE_141.factory, data: encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [made.singleton, initializer(made), 12n] }) })
    expect((await client.waitForTransactionReceipt({ hash: sent })).status).toBe('success')
    team = creationAddress(made, proxyCode)
    await client.transport.request({ method: 'anvil_setBalance', params: [team, toHex(parseEther('0.1'))] })
    for (const w of [a, b, c]) {
      await walletJoin(w, CHAIN, () => w.manager).grant!(w.env, CHAIN, team, none)
      await addSafe(w.env.db, CHAIN, team)
    }
  }, 400_000)

  afterAll(async () => {
    vi.restoreAllMocks()
    vi.unstubAllEnvs()
    NETWORKS_STAND_IN.splice(0)
    for (const w of [a, b, c]) {
      await w?.manager.call('forget').catch(() => {})
      w?.env.db.close()
    }
    relayer?.kill()
    anvil?.kill()
    if (dir) rmSync(dir, { recursive: true, force: true })
  })

  it('A proposes 0.01 ETH, quoted for the costliest two signers; one signature short, it waits', async () => {
    const local = await connectFlat()
    const p = await reviewTeamTransfer(a.env, local, team, to, '0.01')
    expect([p.tx.nonce, p.tx.value, p.tx.refundReceiver, p.threshold]).toEqual([0n, parseEther('0.01'), fee, 2])
    expect(p.quote.total).toBeGreaterThan(0n)
    const steps: string[] = []
    const done = await proposeTeam(a.env, local, p, (s) => steps.push(s))
    first = done.hash
    expect(done.handed).toBeNull()
    expect(steps).toEqual(['Signing the payment', 'Recording it in the relayer’s queue'])
    expect(await teamStanding(a.env, local, team, p.tx, first)).toEqual({ phase: 'signatures', have: 1, of: 2 })
    expect(await waitsForYou(b.env, b.owner, CHAIN, team)).toBe(1)
    expect(await waitsForYou(a.env, a.owner, CHAIN, team)).toBe(0)
  })

  it('B’s confirmation, its answer lost, goes again as the same bytes: the queue keeps one, the key signed once', async () => {
    const local = await connectFlat()
    const signed = async () => (await all<StatelessRecord>(b.env.db, 'stateless')).filter((r) => r.kind === 'flat-payment').length
    const before = await signed()
    loseOnce(/\/confirmations\/$/, 'after')
    await expect(signTeam(b.env, local, team, b.owner, first, none)).rejects.toThrow()
    expect(await signed()).toBe(before + 1)
    // the relayer has it, though B never heard: B's vote counts, and the next try sends the same bytes
    const c1 = await collect(a.env, CHAIN, team, first)
    expect(c1.sigs.map((s) => s.owner).sort()).toEqual([a.owner, b.owner].sort())
    const tx = await queuedTx(b.env, CHAIN, team, first)
    const again = await teamVote(b.env, local, team, tx)
    const listed = c1.checked.filter((x) => x.signer === b.owner)
    expect(listed).toHaveLength(1)
    // the envelope after the contract signature's head and length (safe.ts, contractSignature)
    expect(toHex(listed[0].data!)).toBe(`0x${again.signature.slice(2 + 2 * 97)}`)
    expect(await signed()).toBe(before + 1)
  })

  it('B completes it and hands it in at once; it is paid, the relayer’s refund too, and Activity lists it', async () => {
    const local = await connectFlat()
    const [paid, refunded] = await Promise.all([client.getBalance({ address: to }), client.getBalance({ address: fee })])
    const done = await signTeam(b.env, local, team, b.owner, first, none)
    expect(done.handed?.status).toMatch(/waiting|sent|included/)
    const tx = await queuedTx(a.env, CHAIN, team, first)
    let at = await teamStanding(a.env, local, team, tx, first)
    for (let i = 0; i < 40 && at.phase === 'sending'; i++) {
      await new Promise((r) => setTimeout(r, 250))
      at = await teamStanding(a.env, local, team, tx, first)
    }
    expect(at.phase).toBe('included')
    await finalize()
    at = await teamStanding(a.env, local, team, tx, first)
    expect(at.phase).toBe('paid')
    expect(await client.getBalance({ address: to })).toBe(paid + parseEther('0.01'))
    expect(await client.getBalance({ address: fee })).toBeGreaterThan(refunded)
    const activity = await readFlatActivity(a.env.db, local, team)
    expect(activity.entries.some((e) => e.kind === 'sent' && e.party === to)).toBe(true)
    expect(await waitsForYou(c.env, c.owner, CHAIN, team)).toBe(0)
  })

  it('two proposals at one nonce: the first to complete wins, the other shows as replaced', async () => {
    const local = await connectFlat()
    // both reviewed before either is posted: the same next free nonce
    const p1 = await reviewTeamTransfer(a.env, local, team, to, '0.001')
    const p2 = await reviewTeamTransfer(b.env, local, team, to, '0.002')
    expect([p1.tx.nonce, p2.tx.nonce]).toEqual([1n, 1n])
    await proposeTeam(a.env, local, p1, none)
    await proposeTeam(b.env, local, p2, none)
    expect(await waitsForYou(c.env, c.owner, CHAIN, team)).toBe(2)
    const done = await signTeam(c.env, local, team, c.owner, p2.hash, none)
    expect(done.handed).not.toBeNull()
    let at = await teamStanding(c.env, local, team, p2.tx, p2.hash)
    for (let i = 0; i < 40 && at.phase === 'sending'; i++) {
      await new Promise((r) => setTimeout(r, 250))
      at = await teamStanding(c.env, local, team, p2.tx, p2.hash)
    }
    await finalize()
    expect((await teamStanding(c.env, local, team, p2.tx, p2.hash)).phase).toBe('paid')
    expect(await teamStanding(a.env, local, team, p1.tx, p1.hash)).toEqual({ phase: 'failed', why: TEAM_TEXTS.replaced })
    await expect(signTeam(c.env, local, team, c.owner, p1.hash, none)).rejects.toThrow(/nonce/)
    expect(await waitsForYou(c.env, c.owner, CHAIN, team)).toBe(0)
  })

  it('a hand-in that never reached the relayer: fully signed, it waits as ready, and Send hands it in', async () => {
    const local = await connectFlat()
    const p = await reviewTeamTransfer(c.env, local, team, to, '0.003')
    await proposeTeam(c.env, local, p, none)
    loseOnce(/\/transactions$/, 'before')
    await expect(signTeam(a.env, local, team, a.owner, p.hash, none)).rejects.toThrow()
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'ready', have: 2, of: 2 })
    const rec = await sendTeam(a.env, CHAIN, team, p.hash, none)
    expect(rec.status).toMatch(/waiting|sent|included/)
    let at = await teamStanding(c.env, local, team, p.tx, p.hash)
    for (let i = 0; i < 40 && at.phase === 'sending'; i++) {
      await new Promise((r) => setTimeout(r, 250))
      at = await teamStanding(c.env, local, team, p.tx, p.hash)
    }
    await finalize()
    expect((await teamStanding(c.env, local, team, p.tx, p.hash)).phase).toBe('paid')
  })
})

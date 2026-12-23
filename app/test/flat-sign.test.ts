// A team Safe's payments from the flat wallet end to end without a public network (S6): a loopback
// Anvil with Sepolia's chain id and the code the wallet pins there (flat-testnet-local.mjs), a
// relayer checkout's testnet mode on it (RELAYER_DIR, flat-testnet-relayer.mjs: a relayer with POST
// /flat/grant), three wallets set up through it, each with its key for a 2-of-3 Safe of their three
// Winterlock signers, made in Safe's factory as a script makes one. A proposes 0.01 ETH, quoted with
// no signers named; one signature short it waits. B's confirmation completes it, its answer lost:
// found in the relayer's queue, it counts as posted and is handed in; it is paid, the refund too, and
// Activity lists it. Two proposals at one nonce: the first to complete wins and the other shows as
// replaced. A payment of all of a Safe's ETH, the shared Safe's or the wallet's own, leaves nothing for
// the fee: the relayer refuses its quote, and the review says so in the wallet's words (Q323). The
// retries on the result screen and the review: a proposal whose answer was lost, posted
// again as the same bytes; a confirmation that never left, which says the relayer may have kept it;
// a hand-in that never reached the relayer, made by Send. One executed directly, without the relayer,
// reads as paid. A vote on a call to the Safe itself (C's addOwnerWithThreshold of an ordinary key at
// threshold 1, a setGuard) is refused before B's key signs. A hand-in at a later nonce says it waits
// for the earlier one. Skipped unless RELAYER_DIR names a relayer checkout with /flat/grant and the
// contracts are compiled.

import { type ChildProcess, spawn } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { type Address, type Hex, encodeFunctionData, getAddress, parseAbi, parseEther, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { stageTestnet } from '../scripts/flat-testnet-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { flatNetwork } from '../src/lib/account-networks'
import { NETWORKS_STAND_IN } from '../src/lib/chain'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { flatRecords, readFlatActivity } from '../src/lib/flat-home'
import { exactUnits } from '../src/lib/amounts'
import { FACTORY_ABI, connectFlat, readFlat, selectFlatNetwork, setupFlat, teamState, teamVote } from '../src/lib/flat-owner'
import { LOW_ETH, LowEth } from '../src/lib/flat-relay'
import { reviewTransfer } from '../src/lib/flat-transfer'
import { collect, safeTxHash } from '../src/lib/flows'
import { type Core, Refused } from '../src/lib/keylog'
import { POST_TEXTS, postProposal, queuesFor } from '../src/lib/queues'
import { SAFE_ABI, type SafeTx, batchTx, execCalldata, pack, safeTx } from '../src/lib/safe'
import { addSafe } from '../src/lib/safe-list'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { FeeMovedError, TEAM_TEXTS, proposeTeam, queuedTx, reviewAgain, reviewTeamTransfer, sendTeam, signTeam, teamStanding } from '../src/lib/team-send'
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
  const cosigner = privateKeyToAccount(generatePrivateKey())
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
  /** How many times `w`'s keys have signed a payment. */
  const signed = async (w: Wallet) => (await all<StatelessRecord>(w.env.db, 'stateless')).filter((r) => r.kind === 'flat-payment').length
  /** Where it stands, once the relayer's sending is over. */
  async function settled(w: Wallet, tx: Parameters<typeof teamStanding>[3], hash: Hex) {
    const local = await connectFlat()
    let at = await teamStanding(w.env, local, team, tx, hash)
    for (let i = 0; i < 40 && at.phase === 'sending'; i++) {
      await new Promise((r) => setTimeout(r, 250))
      at = await teamStanding(w.env, local, team, tx, hash)
    }
    return at
  }
  let balances: [bigint, bigint]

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
    const made = { singleton: SAFE_141.singletonL2, owners: [a.owner, b.owner, c.owner, cosigner.address], threshold: 2, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: '12' }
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

  it('where the ETH doesn’t cover what a payment sends and the fee, the relayer refuses its quote and the review says so in LOW_ETH’s words (Q323): the shared Safe’s in its own (Q329), and the wallet’s own', async () => {
    const local = await connectFlat()
    const held = await client.getBalance({ address: team })
    const shared = await reviewTeamTransfer(a.env, local, team, to, exactUnits(held, 18)).catch((e) => e)
    expect(shared).toBeInstanceOf(LowEth)
    expect(shared.message).toBe(`${LOW_ETH.shared} It holds ${exactUnits(held, 18)} ETH, and this transaction sends ${exactUnits(held, 18)} ETH.`)
    const own = await readFlat(a.env, local)
    expect(own.balance).toBeGreaterThan(0n)
    const mine = await reviewTransfer(a.env.db, local, own, to, exactUnits(own.balance, 18)).catch((e) => e)
    expect(mine).toBeInstanceOf(LowEth)
    expect(mine.message).toBe(`${LOW_ETH.said} It holds ${exactUnits(own.balance, 18)} ETH, and this transaction sends ${exactUnits(own.balance, 18)} ETH.`)
  })

  it('B’s confirmation completes it, its answer lost: found in the relayer’s queue, it counts as posted and is handed in; the key signed once, the bytes a retry would send', async () => {
    const local = await connectFlat()
    balances = await Promise.all([client.getBalance({ address: to }), client.getBalance({ address: fee })])
    const before = await signed(b)
    loseOnce(/\/confirmations\/$/, 'after')
    const done = await signTeam(b.env, local, team, b.owner, first, none)
    expect(done.handed?.status).toMatch(/waiting|sent|included/)
    expect(await signed(b)).toBe(before + 1)
    // the relayer has it, though B never heard: B's vote counts once, the same bytes the next try sends
    const c1 = await collect(a.env, CHAIN, team, first)
    expect(c1.sigs.map((s) => s.owner).sort()).toEqual([a.owner, b.owner].sort())
    const tx = await queuedTx(b.env, CHAIN, team, first)
    const again = await teamVote(b.env, local, team, tx)
    const listed = c1.checked.filter((x) => x.signer === b.owner)
    expect(listed).toHaveLength(1)
    // the envelope after the contract signature's head and length (safe.ts, contractSignature)
    expect(toHex(listed[0].data!)).toBe(`0x${again.signature.slice(2 + 2 * 97)}`)
    expect(await signed(b)).toBe(before + 1)
  })

  it('it is paid, the relayer’s refund too; Activity lists it, recorded under A’s key’s registration', async () => {
    const local = await connectFlat()
    const tx = await queuedTx(a.env, CHAIN, team, first)
    let at = await settled(a, tx, first)
    expect(at).toMatchObject({ phase: 'included', ok: true })
    // in its block: Activity lists it, final in a few minutes, and nothing is recorded yet
    const sent = async () => (await readFlatActivity(a.env.db, local, team)).entries.find((e) => e.id === first)
    expect(await sent()).toMatchObject({ kind: 'sent', party: to, ok: true, settling: true })
    expect(await flatRecords(a.env.db, CHAIN, team)).toEqual([])
    await finalize()
    // the outcome is recorded only as a screen sees it final; till then the hint says it is
    expect((await sent())!.settling).toBeUndefined()
    at = await teamStanding(a.env, local, team, tx, first)
    expect(at.phase).toBe('paid')
    const [paid, refunded] = balances
    expect(await client.getBalance({ address: to })).toBe(paid + parseEther('0.01'))
    expect(await client.getBalance({ address: fee })).toBeGreaterThan(refunded)
    const activity = await readFlatActivity(a.env.db, local, team)
    expect(activity.entries.filter((e) => e.kind === 'sent' && e.party === to)).toHaveLength(1)
    const registration = (await teamState(a.env, local, team)).registration
    expect(registration).toMatch(/^0x[0-9a-f]{64}$/)
    expect(await get(a.env.db, 'settings', `flat-outcome.v1:${CHAIN}:${team}:${first}:${registration}`)).toBeDefined()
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

  it('the retries: a proposal whose answer was lost is posted, and again from the result screen as the same bytes; a confirmation that never left says the relayer may have kept it, and goes again; a hand-in that never reached the relayer is made by Send', async () => {
    const local = await connectFlat()
    const p = await reviewTeamTransfer(c.env, local, team, to, '0.003')
    const byC = await signed(c)
    loseOnce(/\/multisig-transactions\/$/, 'after')
    expect((await proposeTeam(c.env, local, p, none)).handed).toBeNull()
    // the result screen's Hold to send it again
    await proposeTeam(c.env, local, p, none)
    expect(await signed(c)).toBe(byC + 1)
    expect((await collect(a.env, CHAIN, team, p.hash)).sigs.map((s) => s.owner)).toEqual([c.owner])
    // the review's Hold to sign, its request lost on the way: nothing reached the relayer
    const byA = await signed(a)
    loseOnce(/\/confirmations\/$/, 'before')
    const lostErr = await signTeam(a.env, local, team, a.owner, p.hash, none).catch((e: unknown) => e)
    expect(lostErr).not.toBeInstanceOf(Refused)
    expect((lostErr as Error).message).toBe(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'signatures', have: 1, of: 2 })
    // again: the same bytes reach it, and the hand-in never does
    loseOnce(/\/transactions$/, 'before')
    await expect(signTeam(a.env, local, team, a.owner, p.hash, none)).rejects.toThrow()
    expect(await signed(a)).toBe(byA + 1)
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'ready', have: 2, of: 2 })
    const rec = await sendTeam(a.env, CHAIN, team, p.hash, none)
    expect(rec.status).toMatch(/waiting|sent|included/)
    await settled(c, p.tx, p.hash)
    await finalize()
    expect((await teamStanding(c.env, local, team, p.tx, p.hash)).phase).toBe('paid')
  })

  it('a signed fee the relayer no longer takes, as ETH’s price moved: said so, not sent again for nothing; the same call at the same nonce reviewed again at a new quote, signed only when proposed; one of the two goes through', async () => {
    const local = await connectFlat()
    // the words are the relayer's own
    const words = 'the refund doesn’t cover this relayer’s fee: ask for a quote'
    expect(readFileSync(join(RELAYER_DIR!, 'src/handin.ts'), 'utf8')).toContain(words)
    /** the gas price moves, so a new quote is another transaction */
    const gasMoves = async (gwei: number) => {
      await client.transport.request({ method: 'anvil_setNextBlockBaseFeePerGas', params: [toHex(gwei * 1e9)] })
      await client.transport.request({ method: 'anvil_mine', params: ['0x1'] })
    }
    const p = await reviewTeamTransfer(c.env, local, team, to, '0.0035')
    await proposeTeam(c.env, local, p, none)
    const realFetch = globalThis.fetch
    const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const url = String(input instanceof Request ? input.url : input)
      if (/\/transactions$/.test(url) && init?.method === 'POST') return Response.json({ error: words }, { status: 400 })
      return realFetch(input, init)
    })
    try {
      await expect(signTeam(a.env, local, team, a.owner, p.hash, none)).rejects.toBeInstanceOf(FeeMovedError)
      expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'ready', have: 2, of: 2 })
      await expect(sendTeam(c.env, CHAIN, team, p.hash, none)).rejects.toThrow(TEAM_TEXTS.moved)
    } finally {
      spy.mockRestore()
    }
    await gasMoves(3)
    const before = await signed(c)
    const again = await reviewAgain(c.env, local, team, p.tx)
    // the review signs nothing and posts nothing
    expect(await signed(c)).toBe(before)
    await expect(collect(a.env, CHAIN, team, again.hash)).rejects.toThrow()
    expect(again.hash).not.toBe(p.hash)
    const call = ({ to, value, data, operation, nonce }: SafeTx) => ({ to, value, data, operation, nonce })
    expect(call(again.tx)).toEqual(call(p.tx))
    expect(again.quote.total).not.toBe(p.quote.total)
    await proposeTeam(c.env, local, again, none)
    expect(await signed(c)).toBe(before + 1)
    expect(await teamStanding(c.env, local, team, again.tx, again.hash)).toEqual({ phase: 'signatures', have: 1, of: 2 })
    // the first isn't cancelled
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'ready', have: 2, of: 2 })
    // the queue takes two of one signer at a nonce: a third is refused before anything is signed
    await gasMoves(5)
    await expect(reviewAgain(c.env, local, team, p.tx)).rejects.toThrow(/its most for one signer/)
    expect(await signed(c)).toBe(before + 1)
    // anything but a plain transfer isn't built again
    await expect(reviewAgain(c.env, local, team, safeTx({ to, data: '0x12345678', nonce: p.tx.nonce }))).rejects.toThrow(TEAM_TEXTS.notAgain)
    await gasMoves(1)
    await signTeam(a.env, local, team, a.owner, again.hash, none)
    await settled(c, again.tx, again.hash)
    await finalize()
    expect((await teamStanding(c.env, local, team, again.tx, again.hash)).phase).toBe('paid')
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'failed', why: TEAM_TEXTS.replaced })
    await expect(reviewAgain(c.env, local, team, p.tx)).rejects.toThrow(TEAM_TEXTS.replaced)
  })

  it('one executed directly with the queue’s signatures, never handed in: paid, not replaced', async () => {
    const local = await connectFlat()
    const p = await reviewTeamTransfer(c.env, local, team, to, '0.004')
    await proposeTeam(c.env, local, p, none)
    loseOnce(/\/transactions$/, 'before')
    await expect(signTeam(a.env, local, team, a.owner, p.hash, none)).rejects.toThrow()
    const { sigs } = await collect(c.env, CHAIN, team, p.hash)
    const [sender] = await client.getAddresses()
    const sent = await client.sendTransaction({ chain: null, account: sender, to: team, data: execCalldata(p.tx, pack(sigs)) })
    expect((await client.waitForTransactionReceipt({ hash: sent })).status).toBe('success')
    await finalize()
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'paid', transaction: sent })
    // once executed on chain, a relayer outage still resolves paid from the chain
    const realFetch = globalThis.fetch
    const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const url = String(input instanceof Request ? input.url : input)
      if (url.includes(`/transactions/${p.hash}`)) throw new TypeError('fetch failed')
      return realFetch(input, init)
    })
    try {
      expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'paid', transaction: sent })
    } finally {
      spy.mockRestore()
    }
  })

  it('one that fails on chain: Activity lists it as failed once its block is final, with its fee, for its details to open (#336)', async () => {
    const local = await connectFlat()
    const p = await reviewTeamTransfer(c.env, local, team, to, '0.004')
    await proposeTeam(c.env, local, p, none)
    loseOnce(/\/transactions$/, 'before')
    await expect(signTeam(a.env, local, team, a.owner, p.hash, none)).rejects.toThrow()
    const { sigs } = await collect(c.env, CHAIN, team, p.hash)
    const [sender] = await client.getAddresses()
    const setCode = (code: Hex) => client.transport.request({ method: 'anvil_setCode', params: [to, code] })
    await setCode('0x60006000fd') // the recipient refuses it: the Safe's call reverts
    // refusing until its block is made, which can be after the send answers
    const run = async () => {
      const hash = await client.sendTransaction({ chain: null, account: sender, to: team, data: execCalldata(p.tx, pack(sigs)) })
      expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
      return hash
    }
    const sent = await run().finally(() => setCode('0x'))
    const listed = async () => (await readFlatActivity(c.env.db, local, team)).entries.find((e) => e.id === p.hash)
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toMatchObject({ phase: 'included', transaction: sent, ok: false })
    expect(await listed()).toBeUndefined()
    await finalize()
    expect(await teamStanding(c.env, local, team, p.tx, p.hash)).toEqual({ phase: 'failed', transaction: sent, why: TEAM_TEXTS.failed })
    const entry = await listed()
    expect(entry).toMatchObject({ kind: 'sent', party: to, ok: false, hash: sent, moved: [{ fee: true, way: 'out', symbol: 'ETH' }] })
    expect(entry!.moved![0].value).toBeGreaterThan(0n)
  })

  it('a vote on a call to the Safe itself, a delegatecall or a batch is refused before B’s key signs; a later payment handed in waits for that nonce and rejects during a relayer outage', async () => {
    const local = await connectFlat()
    const nonce = await client.readContract({ address: team, abi: SAFE_ABI, functionName: 'nonce' })
    const SELF = parseAbi(['function addOwnerWithThreshold(address owner, uint256 threshold)', 'function setGuard(address guard)'])
    const calls = [
      { tx: safeTx({ to: team, data: encodeFunctionData({ abi: SELF, functionName: 'addOwnerWithThreshold', args: [privateKeyToAccount(generatePrivateKey()).address, 1n] }), nonce }), why: TEAM_TEXTS.selfCall('addOwnerWithThreshold') },
      { tx: safeTx({ to: team, data: encodeFunctionData({ abi: SELF, functionName: 'setGuard', args: [to] }), nonce }), why: TEAM_TEXTS.selfCall('setGuard') },
      { tx: safeTx({ to, value: 0n, data: '0x12345678', operation: 1, nonce: nonce + 1n }), why: TEAM_TEXTS.notCall },
      { tx: batchTx([{ to, value: 1n, data: '0x' }, { to, value: 2n, data: '0x' }], nonce + 1n), why: TEAM_TEXTS.notCall },
    ]
    const byB = await signed(b)
    const byC = await signed(c)
    for (const { tx, why } of calls) {
      // teamVote itself refuses before signing
      await expect(teamVote(c.env, local, team, tx)).rejects.toThrow(why)
      // an ordinary co-signer proposes it, as a wallet without this check would
      const hash = await safeTxHash(c.env.core, CHAIN, team, tx)
      const sig = await cosigner.sign({ hash })
      await postProposal(await queuesFor(c.env.db, CHAIN), team, tx, hash, cosigner.address, sig, none)
      await expect(signTeam(b.env, local, team, b.owner, hash, none)).rejects.toThrow(why)
      expect((await collect(a.env, CHAIN, team, hash)).sigs.map((s) => s.owner)).toEqual([cosigner.address])
    }
    expect(await signed(b)).toBe(byB)
    expect(await signed(c)).toBe(byC)
    // a payment at the next free nonce, fully signed and handed in, waits behind them
    const p = await reviewTeamTransfer(a.env, local, team, to, '0.005')
    expect(p.tx.nonce).toBe(nonce + 2n)
    await proposeTeam(a.env, local, p, none)
    expect((await signTeam(b.env, local, team, b.owner, p.hash, none)).handed?.status).toBe('waiting')
    expect(await teamStanding(a.env, local, team, p.tx, p.hash)).toEqual({ phase: 'sending', behind: nonce })
    // during a relayer outage, teamStanding rejects rather than falling through to ready (duplicate hand-in)
    const realFetch = globalThis.fetch
    const spy = vi.spyOn(globalThis, 'fetch').mockImplementation(async (input, init) => {
      const url = String(input instanceof Request ? input.url : input)
      if (url.includes(`/transactions/${p.hash}`)) throw new TypeError('fetch failed')
      return realFetch(input, init)
    })
    try {
      await expect(teamStanding(a.env, local, team, p.tx, p.hash)).rejects.toThrow(/doesn’t answer/)
    } finally {
      spy.mockRestore()
    }
  })
})

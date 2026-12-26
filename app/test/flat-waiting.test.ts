// What waits in a team Safe, its approvals counted as the Safe counts them, end to end without a
// public network: a loopback Anvil with Sepolia's chain id and the code the wallet pins there
// (flat-testnet-local.mjs), a relayer checkout's testnet mode on it (RELAYER_DIR,
// flat-testnet-relayer.mjs: a relayer with POST /flat/grant), two wallets set up through it, and a
// 2-of-3 Safe of their two Winterlock signers and an ordinary key, made in Safe's factory as a
// script makes one. Each wallet gets its key for the Safe through the relayer. B proposes a payment
// with its vote, posted to the relayer's queue alone; A's queue read lists it with B's vote counted
// (lib/confirmations.ts: through the Safe's checkNSignatures, its nonce set to the transaction's +
// 1), so it waits for A's signature on Home's block, the switcher's count and Adding a Safe's end.
// The ordinary key's confirmation completes it, and the Safe executes it with the signatures the
// wallet counted. Skipped unless RELAYER_DIR names a relayer checkout with /flat/grant and the
// contracts are compiled.

import { type ChildProcess, spawn } from 'node:child_process'
import { existsSync, mkdtempSync, rmSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { type Address, type Hex, bytesToHex, encodeFunctionData, getAddress, hexToBytes, parseEther, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { stageTestnet } from '../scripts/flat-testnet-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { flatNetwork } from '../src/lib/account-networks'
import { NETWORKS_STAND_IN } from '../src/lib/chain'
import { FACTORY_ABI, connectFlat, selectFlatNetwork, setupFlat, teamVote } from '../src/lib/flat-owner'
import { collect, queue } from '../src/lib/flows'
import type { Core } from '../src/lib/keylog'
import { FLAT_NO_COPY, postConfirmation, postProposal, queuesFor } from '../src/lib/queues'
import { execCalldata, pack, safeTx } from '../src/lib/safe'
import { addSafe } from '../src/lib/safe-list'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { waitingKey } from '../src/lib/waiting-badge'
import { waitsForYou, walletJoin, walletWaits } from '../src/screens/wallet-team'
import { directCore, freshDb, relayerKeyTypes, wasm } from './flat-helpers'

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

describe.skipIf(!RELAYER_DIR || !built).each(relayerKeyTypes())('what waits in a team Safe, counted as the Safe counts it, through the relayer on a copy of Sepolia, payment keys of %s', (type) => {
  let anvil: ChildProcess
  let relayer: ChildProcess
  let dir: string
  let client: Awaited<ReturnType<typeof stageTestnet>>['client']
  let a: Wallet
  let b: Wallet
  let team: Address
  const key = privateKeyToAccount(generatePrivateKey())
  const to = getAddress(toHex(0xbeef, { size: 20 }))
  const pay = safeTx({ to, value: parseEther('0.001'), nonce: 0n })
  let hash: Hex
  let vote: Hex

  async function wallet(): Promise<Wallet> {
    const session = flatManagerOps(wasm)
    const manager = { call: async (method: string, args: unknown, progress?: unknown) => (session as any)[method](args, progress ?? (() => {})), end: () => {} } as Core & { end(): void }
    const env = { db: (await freshDb()).db, core: directCore() }
    // Safe's service would be asked on Sepolia: not from a test
    await setServiceOn(env.db, SAFE_SERVICE_ID, false)
    const set = await setupFlat(env, manager, await connectFlat(), undefined, type)
    await addSafe(env.db, CHAIN, set.safe, true)
    return { env, manager, owner: set.owner, safe: set.safe }
  }

  beforeAll(async () => {
    dir = mkdtempSync(join(tmpdir(), 'flat-waiting-'))
    // Anvil 1.10 runs a later hardfork than Sepolia's unless told (#313)
    anvil = spawn(join(process.env.HOME!, '.foundry/bin/anvil'), ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(CHAIN), '--hardfork', 'prague'], { stdio: ['ignore', 'pipe', 'inherit'] })
    const [, at] = await until(anvil, /^Listening on (127\.0\.0\.1:\d+)/, 'Anvil')
    const rpc = `http://${at}`
    const chain = await stageTestnet(rpc, CHAIN)
    client = chain.client
    const keys = { sender: generatePrivateKey(), setup: generatePrivateKey(), fee: getAddress(toHex(crypto.getRandomValues(new Uint8Array(20)))) }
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
        RELAYER_SENDER_KEY: keys.sender, RELAYER_SETUP_KEY: keys.setup, RELAYER_FEE_ACCOUNT: keys.fee,
        [`RELAYER_SETUPS_PER_DAY_${CHAIN}`]: '10', [`RELAYER_FIRST_BALANCES_PER_DAY_${CHAIN}`]: '10',
        [`RELAYER_FIRST_ETH_WEI_${CHAIN}`]: String(parseEther('0.01')), [`RELAYER_FIRST_ETH_PER_DAY_${CHAIN}`]: '10',
        ...chain.relayerEnv,
      },
    })
    await until(relayer, /^relayer on http:\/\/127\.0\.0\.1:/, 'The relayer')
    // the test networks' wallet on this copy, its relayer this one (flat-networks.ts, flat-relay.ts)
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', `http://127.0.0.1:${port}`)
    vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, rpc)
    selectFlatNetwork(CHAIN)
    // the screens' reads of the wallet's one network, as the shell gives them (wallet-shell.tsx)
    flatNetwork(CHAIN, rpc)
    a = await wallet()
    b = await wallet()

    // Their two signers and an ordinary key, 2 of 3, from Safe's factory as a script makes it
    const [sender] = await client.getAddresses()
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const c = { singleton: SAFE_141.singletonL2, owners: [a.owner, b.owner, key.address], threshold: 2, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: '11' }
    const made = await client.sendTransaction({ chain: null, account: sender, to: SAFE_141.factory, data: encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [c.singleton, initializer(c), 11n] }) })
    expect((await client.waitForTransactionReceipt({ hash: made })).status).toBe('success')
    team = creationAddress(c, proxyCode)
    await client.transport.request({ method: 'anvil_setBalance', params: [team, toHex(parseEther('0.01'))] })
    // each wallet's key for it, through the relayer's POST /flat/grant, and the Safe in its list
    for (const w of [a, b]) {
      await walletJoin(w, CHAIN, () => w.manager).grant!(w.env, CHAIN, team, () => {})
      await addSafe(w.env.db, CHAIN, team)
    }
  }, 300_000)

  afterAll(async () => {
    vi.unstubAllEnvs()
    NETWORKS_STAND_IN.splice(0)
    for (const w of [a, b]) {
      await w?.manager.call('forget').catch(() => {})
      w?.env.db.close()
    }
    relayer?.kill()
    anvil?.kill()
    if (dir) rmSync(dir, { recursive: true, force: true })
  })

  it('B’s proposal goes to the relayer’s queue alone, its vote as it signed it', async () => {
    const local = await connectFlat()
    ;({ hash, signature: vote } = await teamVote(b.env, local, team, pay))
    const steps: string[] = []
    const posted = await postProposal(await queuesFor(b.env.db, CHAIN), team, pay, hash, b.owner, vote, (s) => steps.push(s))
    expect(posted.mirror).toBe(FLAT_NO_COPY)
    expect(steps).toEqual(['Recording it in the relayer’s queue'])
    // a vote is over the size Safe's service takes (#301)
    expect(hexToBytes(vote).length).toBeGreaterThan(5000)
  })

  it('A reads it with B’s vote counted, 1 of 2: it waits for A’s signature on Home’s block, the switcher’s count and Adding a Safe’s end', async () => {
    const { items, state } = await queue(a.env, { owner: a.owner }, CHAIN, team, 0)
    expect(items).toHaveLength(1)
    expect(items[0]).toMatchObject({ hash, hashOk: true, confirmations: 1, notCounted: 0, mine: false, held: ['relayer'] })
    expect(items[0].signatures.map((v) => [v.shown, v.verdict, v.who])).toEqual([[b.owner, 'counts', 'owner']])
    expect([state.threshold, state.nonce]).toEqual([2, 0])
    expect(await waitsForYou(a.env, a.owner, CHAIN, team)).toBe(1)
    expect(await walletWaits(a.env, a, CHAIN)(a.env.db)).toEqual(new Map([[waitingKey(CHAIN, team), 1]]))
    expect(await walletJoin(a, CHAIN, () => a.manager).waits!(a.env, CHAIN, team)).toBe(1)
    // B signed it: nothing waits for B, and B's count is B's own
    const mine = await queue(b.env, { owner: b.owner }, CHAIN, team, 0)
    expect(mine.items[0]).toMatchObject({ confirmations: 1, mine: true })
    expect(await waitsForYou(b.env, b.owner, CHAIN, team)).toBe(0)
  })

  it('a forged vote isn’t taken, and listed by a queue it would count nowhere', async () => {
    const forged = hexToBytes(vote)
    forged[97 + 416 + 100] ^= 1
    await expect(postConfirmation(await queuesFor(b.env.db, CHAIN), team, pay, hash, b.owner, bytesToHex(forged), () => {})).rejects.toThrow(/doesn’t count/)
    const c = await collect(a.env, CHAIN, team, hash)
    expect(c.sigs.map((s) => s.owner)).toEqual([b.owner])
  })

  it('the ordinary key’s confirmation completes it: 2 of 2, nothing waits; the Safe executes it with the signatures the wallet counted', async () => {
    await postConfirmation(await queuesFor(a.env.db, CHAIN), team, pay, hash, key.address, await key.sign({ hash }), () => {})
    const { items } = await queue(a.env, { owner: a.owner }, CHAIN, team, 0)
    expect(items[0]).toMatchObject({ confirmations: 2, notCounted: 0 })
    expect(await waitsForYou(a.env, a.owner, CHAIN, team)).toBe(0)
    const c = await collect(a.env, CHAIN, team, hash)
    expect(c.sigs.map((s) => s.owner).sort()).toEqual([b.owner, key.address].sort())
    const [sender] = await client.getAddresses()
    const paid = await client.getBalance({ address: to })
    const sent = await client.sendTransaction({ chain: null, account: sender, to: team, data: execCalldata(pay, pack(c.sigs)) })
    expect((await client.waitForTransactionReceipt({ hash: sent })).status).toBe('success')
    expect(await client.getBalance({ address: to })).toBe(paid + pay.value)
    // its nonce used: it waits no more, and B's vote at it counts no more
    expect((await queue(a.env, { owner: a.owner }, CHAIN, team, 1)).items).toEqual([])
    expect(await waitsForYou(a.env, a.owner, CHAIN, team)).toBe(0)
    const stale = await collect(a.env, CHAIN, team, hash)
    expect(stale.checked.find((x) => x.signer === b.owner)).toMatchObject({ counts: false, why: 'invalid' })
  })
})

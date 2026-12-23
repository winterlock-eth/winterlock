// Adding a Safe in the flat wallet on a test network (screens/wallet-team.tsx, the wallet's JoinPort),
// end to end without a public network: a loopback Anvil with Sepolia's chain id and the code the
// wallet pins there (flat-testnet-local.mjs), a relayer checkout's testnet mode on it (RELAYER_DIR,
// flat-testnet-relayer.mjs: a relayer with POST /flat/grant), and a wallet set up through it. Its
// signer is added to a Safe of two ordinary keys (addOwnerWithThreshold, 2 of 3); the wallet finds
// the Safe by its AddedOwner log, reads it, gets its key through the relayer's sponsored grant, and
// then the relayer lists the Safe by its signer too. Skipped unless RELAYER_DIR names a relayer
// checkout with /flat/grant and the contracts are compiled.

import { type ChildProcess, spawn } from 'node:child_process'
import { existsSync, mkdtempSync, rmSync } from 'node:fs'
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
import { chainById } from '../src/lib/chains'
import { findByRelayer } from '../src/lib/find-safes'
import { FACTORY_ABI, type Local, SHOWN_WAIT_MS, TEAM_ROW, WRITTEN_MS, connectFlat, grantTeamKey, readFlat, replaceFlatDevice, selectFlatNetwork, setupFlat, stored, teamState } from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { execCalldata, safeTx } from '../src/lib/safe'
import { addSafe, joinedSafes } from '../src/lib/safe-list'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { kindsOf, walletJoin } from '../src/screens/wallet-team'
import { directCore, freshDb, wasm } from './flat-helpers'

const CHAIN = 11155111
const RELAYER_DIR = process.env.RELAYER_DIR
const built = existsSync(new URL('../../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json', import.meta.url))
const SAFE_ABI = parseAbi([
  'function addOwnerWithThreshold(address owner, uint256 _threshold)',
  'function getTransactionHash(address to, uint256 value, bytes data, uint8 operation, uint256 safeTxGas, uint256 baseGas, uint256 gasPrice, address gasToken, address refundReceiver, uint256 _nonce) view returns (bytes32)',
])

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

describe.skipIf(!RELAYER_DIR || !built)('Adding a Safe through the relayer on a copy of Sepolia', () => {
  let anvil: ChildProcess
  let relayer: ChildProcess
  let dir: string
  let rpc: string
  let client: Awaited<ReturnType<typeof stageTestnet>>['client']
  let env: { db: IDBDatabase; core: Core }
  let manager: Core & { end(): void }
  let wallet: { owner: Address; safe: Address }
  let team: Address
  const k1 = generatePrivateKey()
  const k2 = privateKeyToAccount(generatePrivateKey()).address

  beforeAll(async () => {
    dir = mkdtempSync(join(tmpdir(), 'flat-join-'))
    // Anvil 1.10 runs a later hardfork than Sepolia's unless told (#313)
    anvil = spawn(join(process.env.HOME!, '.foundry/bin/anvil'), ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(CHAIN), '--hardfork', 'prague'], { stdio: ['ignore', 'pipe', 'inherit'] })
    const [, at] = await until(anvil, /^Listening on (127\.0\.0\.1:\d+)/, 'Anvil')
    rpc = `http://${at}`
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
    const session = flatManagerOps(wasm)
    manager = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as never, end: () => {} }
    env = { db: (await freshDb()).db, core: directCore() }
    // Safe's service would be asked on Sepolia: not from a test
    await setServiceOn(env.db, SAFE_SERVICE_ID, false)
    const set = await setupFlat(env, manager, await connectFlat())
    wallet = { owner: set.owner, safe: set.safe }
    await addSafe(env.db, CHAIN, wallet.safe, true)

    // A Safe of two ordinary keys, 1 of 2, from Safe's factory as a script makes one; then k1 adds
    // the wallet's signer, 2 of 3.
    const [sender] = await client.getAddresses()
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const c = { singleton: SAFE_141.singletonL2, owners: [privateKeyToAccount(k1).address, k2], threshold: 1, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: '7' }
    const send = async (to: Address, data: Hex) => {
      const hash = await client.sendTransaction({ chain: null, account: sender, to, data })
      expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    }
    await send(SAFE_141.factory, encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [c.singleton, initializer(c), 7n] }))
    team = creationAddress(c, proxyCode)
    const add = safeTx({ to: team, nonce: 0n, data: encodeFunctionData({ abi: SAFE_ABI, functionName: 'addOwnerWithThreshold', args: [wallet.owner, 2n] }) })
    const hash = await client.readContract({
      address: team, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [add.to, add.value, add.data, add.operation, add.safeTxGas, add.baseGas, add.gasPrice, add.gasToken, add.refundReceiver, add.nonce],
    })
    await send(team, execCalldata(add, await privateKeyToAccount(k1).sign({ hash })))
  }, 240_000)

  afterAll(async () => {
    vi.unstubAllEnvs()
    NETWORKS_STAND_IN.splice(0)
    await manager?.call('forget').catch(() => {})
    env?.db.close()
    relayer?.kill()
    anvil?.kill()
    if (dir) rmSync(dir, { recursive: true, force: true })
  })

  it('finds the Safe by its AddedOwner log, but not the wallet’s own', async () => {
    const port = walletJoin(wallet, CHAIN, () => manager)
    const steps: string[] = []
    expect(await port.find!(env, (s) => steps.push(s))).toEqual([{ chain: CHAIN, safe: team, chains: [CHAIN], threshold: 2, signers: 3 }])
    expect(steps).toContain('Asking the relayer for Sepolia')
  })

  it('reads it with the wallet’s checks: a signer, each signer’s kind a label', async () => {
    const port = walletJoin(wallet, CHAIN, () => manager)
    expect(await port.read!(env, CHAIN, team)).toEqual({
      signer: true,
      kinds: { [privateKeyToAccount(k1).address.toLowerCase()]: { kind: 'key' }, [k2.toLowerCase()]: { kind: 'key' }, [wallet.owner.toLowerCase()]: { kind: 'winterlock' } },
    })
    await expect(port.read!(env, 84532, team)).rejects.toThrow('works on Sepolia only')
  })

  it('gets this browser’s key for it through the relayer’s POST /flat/grant, in row DEVICE + 2', async () => {
    const port = walletJoin(wallet, CHAIN, () => manager)
    const steps: string[] = []
    expect(await port.keyed!(env, CHAIN, team)).toBe(false)
    await port.grant!(env, CHAIN, team, (s) => steps.push(s))
    expect(steps).toContain('Requesting the sponsored grant from the relayer')
    const local = await connectFlat()
    const st = await teamState(env, local, team)
    expect(st.registration).toMatch(/^0x[0-9a-f]{64}$/)
    expect(await port.keyed!(env, CHAIN, team)).toBe(true)
    expect((await stored(env.db)).teams).toEqual([expect.objectContaining({ chain: CHAIN, safe: team, row: String(TEAM_ROW), registration: st.registration })])
    // its signers, as Signers and threshold shows them: the wallet's own marked
    expect(kindsOf(st.owners, st.owner)[wallet.owner.toLowerCase()]).toEqual({ kind: 'winterlock', yours: true })
    // granted again: nothing more is sent
    await port.grant!(env, CHAIN, team, () => {})
    expect((await teamState(env, local, team)).registration).toBe(st.registration)
  })

  it('then the relayer lists it by the wallet’s signer, and it is in the list beside the wallet', async () => {
    const [r] = await findByRelayer(env, wallet.owner, () => {}, [chainById(CHAIN)])
    expect(r.error).toBeUndefined()
    expect(r.found.filter((f) => f.listed).map((f) => f.safe)).toContain(team)
    await addSafe(env.db, CHAIN, team)
    expect((await joinedSafes(env.db)).map((s) => s.safe)).toEqual([wallet.safe, team])
  })

  /** This page as one of the extension's; gives its storage.session. */
  function extensionPage() {
    const data: Record<string, unknown> = {}
    vi.stubGlobal('location', { protocol: 'chrome-extension:' })
    vi.stubGlobal('chrome', { runtime: {}, storage: { session: {
      get: async (keys: string[]) => Object.fromEntries(keys.filter((k) => k in data).map((k) => [k, data[k]])),
      set: async (items: Record<string, unknown>) => void Object.assign(data, items),
    } } })
    return data
  }

  /** The Safe whose key the first test on a late node grants: the relayer takes a few writes a minute. */
  let late: Address

  /** A new Safe of the wallet's signer and an ordinary key, 1 of 2. */
  async function twoKeySafe(salt: bigint) {
    const [sender] = await client.getAddresses()
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const c = { singleton: SAFE_141.singletonL2, owners: [wallet.owner, k2], threshold: 1, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: String(salt) }
    const hash = await client.sendTransaction({ chain: null, account: sender, to: SAFE_141.factory, data: encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [c.singleton, initializer(c), salt] }) })
    expect((await client.waitForTransactionReceipt({ hash })).status).toBe('success')
    return creationAddress(c, proxyCode)
  }

  /** The wallet's connection where the endpoint's first `reads` heads, from now or from the block of
   * the next write it waits for, are the block before: another node of it, one behind. */
  async function behind(reads: number, from?: bigint): Promise<{ local: Local; left: () => number }> {
    const local = await connectFlat()
    let old = from
    const client = {
      ...local.client,
      getBlockNumber: async () => (old !== undefined && reads > 0 ? (reads--, old) : local.client.getBlockNumber()),
      waitForTransactionReceipt: async (a: Parameters<typeof local.client.waitForTransactionReceipt>[0]) => {
        const receipt = await local.client.waitForTransactionReceipt(a)
        old = receipt.blockNumber - 1n
        return receipt
      },
    }
    return { local: { ...local, client } as Local, left: () => reads }
  }

  it('a Safe’s key just granted, read on a node a block behind: waited for, never missing (#356), by a screen’s own new connection too (#396)', async () => {
    const session = extensionPage()
    try {
      late = await twoKeySafe(8n)
      const { local, left } = await behind(2)
      const { registration } = await grantTeamKey(env, manager, local, late)
      expect(registration).toMatch(/^0x[0-9a-f]{64}$/)
      expect(left()).toBe(0)
      const head = await client.getBlockNumber({ cacheTime: 0 })
      const one = await behind(2, head - 1n)
      expect((await teamState(env, one.local, late)).registration).toBe(registration)
      expect(one.left()).toBe(0)
      const two = await behind(1, head - 1n)
      expect((await readFlat(env, two.local)).safe).toBe(wallet.safe)
      expect(two.left()).toBe(0)
      // for the extension's other pages: the block alone
      expect(session).toEqual({ [`winterlock-written:${CHAIN}`]: { block: String(head), at: expect.any(Number) } })
    } finally {
      vi.unstubAllGlobals()
    }
  }, 30_000)

  it('a node that stays behind: an error after its tries, never a wait without an end, and what it has once the write is old (#396)', async () => {
    const stuck = await behind(Infinity, (await client.getBlockNumber({ cacheTime: 0 })) - 1n)
    vi.useFakeTimers({ toFake: ['setTimeout', 'clearTimeout'] })
    try {
      let said: unknown
      teamState(env, stuck.local, late).then(() => (said = 'read'), (e) => (said = e))
      for (let i = 0; i < 2_000 && !said; i++) {
        await vi.advanceTimersByTimeAsync(SHOWN_WAIT_MS / 10)
        await new Promise((r) => setImmediate(r))
      }
      expect(String(said)).toContain('doesn’t show the wallet’s contract yet. Try again in a moment.')
    } finally {
      vi.useRealTimers()
    }
    const now = vi.spyOn(Date, 'now').mockReturnValue(Date.now() + WRITTEN_MS)
    try {
      expect((await teamState(env, stuck.local, late)).registration).toBeUndefined()
    } finally {
      now.mockRestore()
    }
  }, 30_000)

  it('a write another page of the extension waited for counts here too; a damaged record of one counts for nothing (#396)', async () => {
    const session = extensionPage()
    try {
      const head = await client.getBlockNumber({ cacheTime: 0 })
      await client.transport.request({ method: 'evm_mine' } as never)
      session[`winterlock-written:${CHAIN}`] = { block: String(head + 1n), at: Date.now() }
      const { local, left } = await behind(1, head)
      expect((await teamState(env, local, late)).safe).toBe(late)
      expect(left()).toBe(0)
      session[`winterlock-written:${CHAIN}`] = { block: 'x', at: Date.now() }
      expect((await teamState(env, await connectFlat(), late)).safe).toBe(late)
    } finally {
      vi.unstubAllGlobals()
    }
  }, 30_000)

  it('a device just replaced, read on a node a block behind: waited for, never missing (#356)', async () => {
    const before = await readFlat(env, await connectFlat())
    const { local, left } = await behind(2)
    const after = await replaceFlatDevice(env, manager, local, before)
    expect(after.registration).not.toBe(before.registration)
    expect(left()).toBe(0)
    expect((await readFlat(env, await connectFlat())).registration).toBe(after.registration)
  }, 30_000)

  it('a setup resumed right after the relayer’s, its contracts not on every node yet: waited for, or asked for again and already done (#355)', async () => {
    const other = { db: (await freshDb()).db, core: directCore() }
    try {
      const before = await client.getBlockNumber()
      const set = await setupFlat(other, manager, await connectFlat())
      const signed = (await stored(other.db)).publicKey
      // the code read on a node that shows it, the block on one that doesn't
      const one = await behind(2, before)
      expect(await setupFlat(other, manager, one.local)).toMatchObject({ safe: set.safe, registration: set.registration })
      expect(one.left()).toBe(0)
      // no code yet either: the relayer is asked again, and answers that it is done
      const two = await behind(0)
      const getCode = two.local.client.getCode
      let hidden = 2
      two.local.client.getCode = (async (a: Parameters<typeof getCode>[0]) => (a.blockNumber === undefined && hidden > 0 ? (hidden--, undefined) : getCode(a))) as typeof getCode
      const sent = await client.getBlockNumber()
      expect(await setupFlat(other, manager, two.local)).toMatchObject({ safe: set.safe, registration: set.registration })
      expect(hidden).toBe(0)
      expect(await client.getBlockNumber()).toBe(sent)
      expect((await stored(other.db)).publicKey).toBe(signed)
    } finally {
      other.db.close()
    }
  }, 60_000)
})

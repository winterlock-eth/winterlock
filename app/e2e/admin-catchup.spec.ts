// #17. Two independent forks of the saved Sepolia state with distinct chain IDs. Arbitrum
// Sepolia is just a second EVM domain here. This test makes no assumptions about rollup fees.
// Drop one chain's delivery after a second device pairs, then send both signed changes in order.
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createServer } from 'vite'
import { type Address, hashMessage, parseAbiItem, parseEther } from 'viem'
import { type Page, expect, test } from './fixtures'
import { PASSWORD, haveWords, newWords, pairHere, sendToken, tid, useRelayer } from './admin'
import { FakeService } from './fake-service'
import { BOB, LocalChain, freePort, useLocalRpc } from './local'
import { TestRelayer, haveRelayerBuild } from './relayer'

const SEP = 11155111
const ARB = 421614

test('a missed revocation blocks signing until the relayer catches up in order (#17)', async ({ browser }) => {
  test.skip(!haveRelayerBuild(), 'needs the relayer build')
  const sep = new LocalChain()
  const arb = new LocalChain()
  const relayer = new TestRelayer()
  // Keep the other tests' single-chain dev server and optimize cache separate.
  const cacheDir = mkdtempSync(join(tmpdir(), 'winterlock-catchup-'))
  const port = await freePort()
  const base = `http://localhost:${port}`
  const vite = await createServer({
    cacheDir, server: { host: 'localhost', port, strictPort: true },
    define: { __CHAINS_ON__: JSON.stringify([ARB]) },
  })
  const fresh = async () => {
    const p = await (await browser.newContext()).newPage()
    await p.route(/^https?:\/\/(?!localhost:|127\.0\.0\.1:)/, r => r.abort())
    await new FakeService(sep.client() as any, await sep.client().getBlockNumber()).install(p)
    await useLocalRpc(p, base, sep.url)
    await tid(p, `rpc-edit-${ARB}`).click()
    await tid(p, `rpc-input-${ARB}`).fill(arb.url)
    await tid(p, `rpc-save-${ARB}`).click()
    await expect(tid(p, `rpc-host-${ARB}`)).toHaveText(arb.url)
    await useRelayer(p, base, relayer.url)
    return p
  }
  try {
    await sep.fork('state')
    await arb.fork('state', ARB)
    expect(await arb.client().getChainId()).toBe(ARB)
    await relayer.start(sep, { RELAYER_RPC_421614: arb.url })
    await vite.listen()
    const first = await fresh()
    const { owner, words } = await newWords(first, base)
    await pairHere(first, 1)
    const safe = await sep.createSafe([owner], 17n)
    expect(await arb.createSafe([owner], 17n)).toBe(safe)
    for (const id of [SEP, ARB]) {
      await first.goto(`${base}/#/join/${safe}/${id}`)
      await expect(tid(first, 'join-state')).toHaveAttribute('data-state', 'ready', { timeout: 30_000 })
      await tid(first, 'join-ask').click()
      await expect(tid(first, 'join-state')).toHaveAttribute('data-state', 'joined', { timeout: 180_000 })
    }
    const second = await fresh()
    expect(await haveWords(second, base, words, owner)).toBe(owner)
    await pairHere(second, 2)
    // The first browser signs the removal. Only its request to apply on Sepolia gets lost.
    const apply = `${relayer.url}/admin-operations/apply`
    await first.route(apply, r => r.request().postDataJSON().chainId === SEP ? r.abort() : r.continue())
    await first.goto(`${base}/#/slot/2`)
    await expect(tid(first, 'browser-sign-panel')).toContainText('Operation 3: slot 2 is emptied', { timeout: 60_000 })
    await tid(first, 'browser-sign').click()
    await expect(tid(first, `apply-${ARB}`)).toHaveAttribute('data-status', 'applied', { timeout: 120_000 })
    await expect(tid(first, `apply-${SEP}`)).toHaveAttribute('data-status', 'error')
    await first.unroute(apply)
    const slots = (chain: LocalChain) => chain.client().getLogs({
      address: owner, fromBlock: 0n,
      event: parseAbiItem('event SlotSet(uint256 indexed number, uint256 indexed slot, address verifier, bytes32 key)'),
    }).then(logs => logs.map(l => Number(l.args.number)))
    expect(await slots(arb)).toEqual([1, 2, 3])
    expect(await slots(sep)).toEqual([1])
    const home = `${base}/#/safe/${SEP}/${safe}`
    await first.goto(home)
    await expect(tid(first, 'chain-problem')).toContainText('has applied 1 of the 3', { timeout: 30_000 })
    await expect(tid(first, 'new-transfer')).toBeDisabled()
    expect(await trySigning(first, safe)).toMatchObject({ problem: expect.stringContaining('has applied 1 of the 3'), recorded: 0 })
    await expect(tid(first, 'go-catch-up')).toBeVisible()
    await tid(first, 'go-catch-up').click()
    await expect(tid(first, `chain-${SEP}-status`)).toHaveAttribute('data-status', 'behind')
    await tid(first, `apply-now-${SEP}`).click()
    await expect(tid(first, `chain-${SEP}-counter`)).toContainText('3 admin operations applied', { timeout: 90_000 })
    await expect(tid(first, `chain-${SEP}-status`)).toHaveAttribute('data-status', 'active')
    expect(await slots(sep)).toEqual([1, 2, 3])
    await first.goto(home)
    await expect(tid(first, 'new-transfer')).toBeEnabled({ timeout: 30_000 })
    expect(await trySigning(first, safe)).toEqual({ problem: null, recorded: 1 })
    expect(await trySigning(second, safe)).toMatchObject({ problem: expect.stringContaining('no longer holds'), recorded: 0 })

    // A one-time payment key also works again. The same Safe on the other fork stays untouched.
    const before = await sep.client().getBalance({ address: BOB })
    await tid(first, 'new-transfer').click()
    await sendToken(first)
    await tid(first, 'to-input').fill(BOB)
    await tid(first, 'amount-input').fill('0.01')
    await tid(first, 'review').click()
    await expect(tid(first, 'relayer-cost')).toHaveAttribute('data-nonce', '0', { timeout: 60_000 })
    await tid(first, 'sign-send').click()
    await expect(tid(first, 'done')).toContainText('The relayer sent it: executed', { timeout: 120_000 })
    expect(await sep.client().getBalance({ address: BOB })).toBe(before + parseEther('0.01'))
    expect(await sep.nonceOf(safe)).toBe(1)
    expect(await arb.nonceOf(safe)).toBe(0)
  } finally {
    relayer.stop()
    arb.stop()
    sep.stop()
    await vite.close()
    rmSync(cacheDir, { recursive: true, force: true })
  }
})

// Exercise the same signing path as a site, including the Safe's EIP-1271 check. A refusal
// must leave the signature budget untouched. No key or signature leaves the browser.
async function trySigning(p: Page, safe: Address) {
  return p.evaluate(async ({ chain, safe, hash, password }) => {
    const { openDb, getAdminDevice, signaturesOf } = await import('/src/lib/db.ts' as string)
    const { unlock } = await import('/src/lib/vault.ts' as string)
    const { core } = await import('/src/core/client.ts' as string)
    const { adminSignMessage } = await import('/src/lib/admin-flows.ts' as string)
    const db = await openDb()
    try {
      await unlock(db, password)
      const dev = await getAdminDevice(db)
      const count = async () => (await signaturesOf(db, dev.publicKey)).length
      const before = await count()
      let problem = null
      try {
        await adminSignMessage({ db, core: core() }, dev, chain, safe, hash, 'catch-up', () => {})
      } catch (e) {
        problem = (e as Error).message
      }
      return { problem, recorded: (await count()) - before }
    } finally { db.close() }
  }, { chain: SEP, safe, password: PASSWORD, hash: hashMessage('catch-up') })
}

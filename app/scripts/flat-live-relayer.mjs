// A relayer of one's own for the live test networks: a checkout's testnet mode (RELAYER_DIR, see
// flat-testnet-relayer.mjs) on this machine alone, with a new database and new accounts, which a
// test account pays for (FLAT_LIVE_FUNDER_KEY, in the environment only) and which send back what they
// have left. Run by hand, never in CI: it spends test ETH. Its fees go to that test account.
//
//   FLAT_LIVE_STATE=<file> gets {url, funder} once it listens. SIGTERM or SIGINT ends it.
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createPublicClient, createWalletClient, formatEther, http, parseEther } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { chainById } from '../src/lib/chains.ts'

const { FLAT_LIVE_FUNDER_KEY, FLAT_LIVE_STATE, RELAYER_DIR } = process.env
if (!FLAT_LIVE_FUNDER_KEY || !FLAT_LIVE_STATE || !RELAYER_DIR) throw new Error('Set FLAT_LIVE_FUNDER_KEY, FLAT_LIVE_STATE and RELAYER_DIR.')
delete process.env.FLAT_LIVE_FUNDER_KEY

/** What each account starts with, and the first ETH a new Safe gets: a payment's fee is about
 * 0.0004 ETH on every network. */
const NETWORKS = [
  { id: 11155111, setup: '0.012', sender: '0.004', first: '0.002' },
  { id: 421614, setup: '0.005', sender: '0.002', first: '0.002' },
  { id: 84532, setup: '0.0035', sender: '0.001', first: '0.002' },
].map(n => ({ ...n, name: chainById(n.id).name, rpc: chainById(n.id).defaultRpc }))
const funder = privateKeyToAccount(FLAT_LIVE_FUNDER_KEY)
const keys = { setup: generatePrivateKey(), sender: generatePrivateKey() }
const accounts = { setup: privateKeyToAccount(keys.setup), sender: privateKeyToAccount(keys.sender) }
const { chains } = JSON.parse(readFileSync(new URL('../../contracts/flat-testnets.json', import.meta.url), 'utf8'))
const client = n => createPublicClient({ transport: http(n.rpc, { retryCount: 5, retryDelay: 500 }), pollingInterval: 2_000 })
async function send(n, from, to, value) {
  const hash = await createWalletClient({ account: from, transport: http(n.rpc, { retryCount: 3 }) }).sendTransaction({
    // a node there may suggest a tip of almost nothing, with which a transfer can wait for minutes or be dropped
    chain: null, to, value, ...(n.id === 11155111 ? { maxPriorityFeePerGas: 1_000_000n, maxFeePerGas: 1_000_000n + 4n * (await client(n).getBlock()).baseFeePerGas } : {}),
  })
  if ((await client(n).waitForTransactionReceipt({ hash, timeout: 180_000 })).status !== 'success') throw new Error(`A transfer failed on ${n.name}: ${hash}`)
}

const dir = mkdtempSync(join(tmpdir(), 'flat-live-relayer-'))
// so that nothing is lost if this ends before it sent back what is left
writeFileSync(join(dir, 'accounts.json'), JSON.stringify(keys), { mode: 0o600 })
let child, ending
async function end(code) {
  if (ending) return
  ending = true
  if (child && child.exitCode === null) {
    const exit = once(child, 'exit')
    child.kill('SIGTERM')
    await exit
  }
  const back = await Promise.allSettled(NETWORKS.flatMap(n => Object.values(accounts).map(async from => {
    const [balance, price] = await Promise.all([client(n).getBalance({ address: from.address }), client(n).getGasPrice()])
    // room for an L2's own data fee and a moving price
    const spare = balance - 200_000n * price - parseEther('0.00002')
    if (spare > 0n) await send(n, from, funder.address, spare)
  })))
  for (const n of NETWORKS) console.log(`${n.name}: the test account holds ${formatEther(await client(n).getBalance({ address: funder.address }))} ETH`)
  const failed = back.filter(b => b.status === 'rejected')
  if (failed.length) console.error(`Not all was sent back; the accounts' keys stay in ${dir}: ${failed.map(f => String(f.reason).split('\n')[0]).join('; ')}`)
  else rmSync(dir, { recursive: true, force: true })
  process.exit(failed.length ? 1 : code)
}
for (const signal of ['SIGTERM', 'SIGINT']) process.on(signal, () => void end(0))

try {
  for (const n of NETWORKS) console.log(`${n.name}: the test account holds ${formatEther(await client(n).getBalance({ address: funder.address }))} ETH`)
  // Each network's in turn: one account, whose transfers follow each other.
  await Promise.all(NETWORKS.map(async n => {
    await send(n, funder, accounts.setup.address, parseEther(n.setup))
    await send(n, funder, accounts.sender.address, parseEther(n.sender))
  }))
  const s = createServer().listen(0, '127.0.0.1')
  await once(s, 'listening')
  const { port } = s.address()
  await new Promise(done => s.close(done))
  child = spawn(process.execPath, ['scripts/flat-testnet-relayer.mjs'], {
    stdio: ['ignore', 'pipe', 'inherit'],
    env: {
      PATH: process.env.PATH, HOME: process.env.HOME, RELAYER_DIR, RELAYER_MODE: 'testnet', RELAYER_ENV_FILE: join(dir, 'none.env'),
      RELAYER_DB: join(dir, 'data', 'relayer.sqlite'), RELAYER_HOST: '127.0.0.1', RELAYER_PORT: String(port),
      RELAYER_SENDER_KEY: keys.sender, RELAYER_SETUP_KEY: keys.setup, RELAYER_FEE_ACCOUNT: funder.address,
      // the endpoint the app reads keeps no old events; this one does
      RELAYER_SIGNERS_RPC_11155111: 'https://sepolia.gateway.tenderly.co',
      ...Object.fromEntries(NETWORKS.flatMap(n => [[`RELAYER_RPC_${n.id}`, n.rpc], [`RELAYER_FIRST_ETH_WEI_${n.id}`, String(parseEther(n.first))],
        // where its list of signers starts, also for a checkout that doesn't have this deployment yet
        [`RELAYER_SIGNERS_FROM_${n.id}`, String(chains[n.id].contracts.FlatSafeOwner.block)]])),
    },
  })
  child.on('exit', code => void end(code || 1))
  await new Promise((done, fail) => {
    child.stdout.on('data', d => {
      process.stdout.write(d)
      if (String(d).includes(`relayer on http://127.0.0.1:${port}`)) done()
    })
    setTimeout(() => fail(new Error('The relayer did not start in 90 s')), 90_000).unref()
  })
  writeFileSync(FLAT_LIVE_STATE, JSON.stringify({ url: `http://127.0.0.1:${port}`, funder: funder.address }))
  console.log('ready')
} catch (e) {
  console.error(String(e.message ?? e).split('\n')[0])
  await end(1)
}

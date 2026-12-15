// A loopback Anvil with a test network's chain id (default Base Sepolia, 84532) and the code the
// flat wallet and a relayer in testnet mode pin there, at the real addresses: the seven shared flat
// contracts, deployed through the CREATE2 deployer from the compiled artifacts (their runtime hashes
// are the manifest's), and Safe's canonical contracts from e2e/safe-canonical.json and
// e2e/simulate_tx_accessor.json (anvil_setCode). Stand-ins answer what a relayer reads of the
// network besides, at addresses of their own that the relayer is told of (its local run's
// RELAYER_ETH_USD_FEED_<id> and RELAYER_GAS_PRICE_ORACLE_<id>, `relayerEnv`): an ETH/USD feed (a
// fixed price, updated now) and, on the OP Stack, a GasPriceOracle (a fixed L1 fee). Nothing here
// reaches a public network.
import { spawn } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { concatHex, createWalletClient, encodeDeployData, getAddress, http, keccak256, publicActions } from 'viem'

const contracts = new URL('../../contracts/', import.meta.url)
const read = path => JSON.parse(readFileSync(new URL(path, contracts), 'utf8'))
const fixture = name => JSON.parse(readFileSync(new URL(`../e2e/${name}`, import.meta.url), 'utf8'))

/** Where the stand-ins live on a local copy: nowhere a test network has code. */
const FEED = getAddress('0x000000000000000000000000000000000000feed')
const ORACLE = getAddress('0x0000000000000000000000000000000000001fee')
/** The test networks on the OP Stack, whose relayer reads an L1 fee. */
const OP_STACK = new Set([84532])

/** Any call: latestRoundData's five words, (1, $1,400.00000000, now, now, 1). */
const FEED_CODE = '0x6001600052642098a6780060205242604052426060526001608052' + '60a06000f3'
/** Any call: one word, 1,000 wei (getL1Fee and getOperatorFee alike). */
const ORACLE_CODE = '0x6103e860005260206000f3'

export async function stageTestnet(url, chainId) {
  const endpoint = new URL(url)
  if (endpoint.hostname !== '127.0.0.1' || endpoint.protocol !== 'http:') throw new Error('Use a loopback Anvil URL')
  const client = createWalletClient({ transport: http(url, { fetchOptions: { redirect: 'error' } }), pollingInterval: 50 }).extend(publicActions)
  if (await client.getChainId() !== chainId || !/^anvil/i.test(await client.request({ method: 'web3_clientVersion' })))
    throw new Error(`Expected a loopback Anvil on chain ${chainId}`)
  const [account] = await client.getAddresses()
  const manifest = read('flat-owner.json')
  const runtime = async address => keccak256((await client.getCode({ address })) ?? '0x')
  const setCode = (address, code) => client.request({ method: 'anvil_setCode', params: [address, code] })
  if (await runtime(manifest.deployer) !== manifest.deployerRuntimeKeccak256) throw new Error('Unexpected CREATE2 deployer code')
  for (const [name, pin] of Object.entries(manifest.contracts)) {
    if (!await client.getCode({ address: pin.address })) {
      const file = name.endsWith('Profile') ? 'Profiles' : name
      const { abi, bytecode } = read(`out/${file}.sol/${name}.json`)
      const args = name === 'FlatSafeOwner' ? [manifest.profiles.leanSphincsF, manifest.implementationMaterial] : []
      const data = concatHex([pin.salt, encodeDeployData({ abi, bytecode: bytecode.object, args })])
      const hash = await client.sendTransaction({ chain: null, account, to: manifest.deployer, data })
      if ((await client.waitForTransactionReceipt({ hash })).status !== 'success') throw new Error(`Deployment failed for ${name}`)
    }
    if (await runtime(pin.address) !== pin.runtimeKeccak256) throw new Error(`Unexpected ${name} runtime`)
  }
  const safe = fixture('safe-canonical.json').contracts
  const simulator = fixture('simulate_tx_accessor.json')
  for (const c of [...Object.values(safe), simulator]) {
    if (keccak256(c.code) !== c.codeHash) throw new Error(`Unexpected canonical code for ${c.address}`)
    await setCode(c.address, c.code)
    if (await runtime(c.address) !== c.codeHash) throw new Error(`Unexpected runtime at ${c.address}`)
  }
  await setCode(FEED, FEED_CODE)
  if (OP_STACK.has(chainId)) await setCode(ORACLE, ORACLE_CODE)
  /** The relayer's settings that name the stand-ins (accepted for a loopback RPC only). */
  const relayerEnv = {
    [`RELAYER_ETH_USD_FEED_${chainId}`]: FEED,
    ...OP_STACK.has(chainId) ? { [`RELAYER_GAS_PRICE_ORACLE_${chainId}`]: ORACLE } : {},
  }
  return { url, client, account, manifest, relayerEnv }
}

/** Anvil on a free loopback port with `chainId`, staged. Kill `proc` when done. */
export async function startTestnetCopy(chainId = 84532) {
  const path = process.env.ANVIL ?? resolve(homedir(), '.foundry/bin/anvil')
  const proc = spawn(existsSync(path) ? path : 'anvil', ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(chainId)], { stdio: ['ignore', 'pipe', 'inherit'] })
  const output = createInterface({ input: proc.stdout })
  try {
    for await (const line of output) {
      const match = /^Listening on (127\.0\.0\.1:\d+)/.exec(line)
      if (match) return { proc, ...await stageTestnet('http://' + match[1], chainId) }
    }
    throw new Error('Anvil stopped before startup')
  } catch (error) {
    proc.kill()
    throw error
  } finally {
    output.close()
    proc.stdout.resume()
  }
}

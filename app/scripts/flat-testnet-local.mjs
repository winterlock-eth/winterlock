// A loopback Anvil with a test network's chain id (default Base Sepolia, 84532) and the code the
// flat wallet and a relayer in testnet mode pin there, at the real addresses: the seven shared flat
// contracts, deployed through the CREATE2 deployer from the compiled artifacts (their runtime hashes
// are the manifest's), the experimental leanSPHINCS 160 profile's verifier and adapter the same way
// (flat-local.mjs, deployLean160), and Safe's canonical contracts and Multicall3 from
// e2e/safe-canonical.json, e2e/simulate_tx_accessor.json and e2e/multicall3.json (anvil_setCode). Stand-ins answer what a relayer reads of the
// network besides, at addresses of their own that the relayer is told of (its local run's
// RELAYER_ETH_USD_FEED_<id> and RELAYER_GAS_PRICE_ORACLE_<id>, `relayerEnv`): an ETH/USD feed (a
// fixed price, updated now) and, on the OP Stack, a GasPriceOracle (a fixed L1 fee). Arbitrum's
// NodeInterface has one at its real address (no L1 units). Circle's test
// USDC has a stand-in at its real address (e2e/test-usdc.json, TestUsdc below), where the wallet
// lists it and the relayer gives it; `giveUsdc` sets an account's balance. Nothing here reaches a
// public network.
//
// TestUsdc's source, built with solc 0.8.28, optimizer on, 200 runs, EVM version cancun,
// --metadata-hash none (its runtime code only: anvil_setCode runs no constructor):
//
//   // SPDX-License-Identifier: MIT
//   pragma solidity 0.8.28;
//
//   // A stand-in for Circle's test USDC on a local copy of a test network: balances, transfer, and
//   // EIP-3009's transferWithAuthorization, with which a relayer gives a new Safe its first balance.
//   contract TestUsdc {
//       mapping(address => uint256) public balanceOf;
//       mapping(address => mapping(bytes32 => bool)) public authorizationState;
//
//       event Transfer(address indexed from, address indexed to, uint256 value);
//       event AuthorizationUsed(address indexed authorizer, bytes32 indexed nonce);
//
//       bytes32 private constant DOMAIN = keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
//       bytes32 private constant AUTHORIZATION = keccak256("TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)");
//
//       function name() external pure returns (string memory) { return "USDC"; }
//       function symbol() external pure returns (string memory) { return "USDC"; }
//       function version() external pure returns (string memory) { return "2"; }
//       function decimals() external pure returns (uint8) { return 6; }
//
//       function transfer(address to, uint256 value) external returns (bool) {
//           move(msg.sender, to, value);
//           return true;
//       }
//
//       function transferWithAuthorization(address from, address to, uint256 value, uint256 validAfter, uint256 validBefore, bytes32 nonce, uint8 v, bytes32 r, bytes32 s) external {
//           require(block.timestamp > validAfter && block.timestamp < validBefore, "authorization time");
//           require(!authorizationState[from][nonce], "authorization used");
//           bytes32 domain = keccak256(abi.encode(DOMAIN, keccak256("USDC"), keccak256("2"), block.chainid, address(this)));
//           bytes32 digest = keccak256(abi.encodePacked("\x19\x01", domain, keccak256(abi.encode(AUTHORIZATION, from, to, value, validAfter, validBefore, nonce))));
//           address signer = ecrecover(digest, v, r, s);
//           require(signer != address(0) && signer == from, "invalid signature");
//           authorizationState[from][nonce] = true;
//           emit AuthorizationUsed(from, nonce);
//           move(from, to, value);
//       }
//
//       function move(address from, address to, uint256 value) private {
//           balanceOf[from] -= value;
//           balanceOf[to] += value;
//           emit Transfer(from, to, value);
//       }
//   }
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { existsSync, readFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { homedir } from 'node:os'
import { join, resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { concatHex, createWalletClient, encodeAbiParameters, encodeDeployData, getAddress, http, keccak256, parseEther, publicActions, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { deployLean160 } from './flat-local.mjs'

const contracts = new URL('../../contracts/', import.meta.url)
const read = path => JSON.parse(readFileSync(new URL(path, contracts), 'utf8'))
const fixture = name => JSON.parse(readFileSync(new URL(`../e2e/${name}`, import.meta.url), 'utf8'))

/** Where the stand-ins live on a local copy: nowhere a test network has code. */
const FEED = getAddress('0x000000000000000000000000000000000000feed')
const ORACLE = getAddress('0x0000000000000000000000000000000000001fee')
/** The test networks on the OP Stack, whose relayer reads an L1 fee. */
const OP_STACK = new Set([84532])
/** Anvil runs Sepolia's chain ID with Glamsterdam's gas rules, as Sepolia does. The owner's creation
 * took 30,556,988 gas there (contracts/flat-testnets.json), more than Anvil's usual block holds and
 * than it estimates. */
const SEPOLIA = 11155111
const SEPOLIA_BLOCK_GAS = 60_000_000
const SEPOLIA_DEPLOY_GAS = 34_000_000n
/** The block gas once staged. An eth_call without a gas limit takes the block's in Anvil, and above
 * this cap (EIP-7825) new storage is paid apart: Safe's simulation of a call then leaves it out of
 * its estimate, which a public Sepolia node's answer includes (21 Dec 2026). */
const SEPOLIA_CALL_GAS = 16_777_216
/** Circle's test USDC on each test network, as the wallet lists it (src/lib/flat-tokens.ts) and a
 * relayer gives it: where the stand-in goes. */
export const TEST_USDC = {
  84532: getAddress('0x036CbD53842c5426634e7929541eC2318f3dCF7e'),
  421614: getAddress('0x75faf114eafb1BDbe2F0316DF893fd58CE46AA4d'),
  11155111: getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238'),
}

/** Any call: latestRoundData's five words, (1, $1,400.00000000, now, now, 1). */
const FEED_CODE = '0x6001600052642098a6780060205242604052426060526001608052' + '60a06000f3'
/** Any call: one word, 1,000 wei (getL1Fee and getOperatorFee alike). */
const ORACLE_CODE = '0x6103e860005260206000f3'
/** Arbitrum's NodeInterface, at its real address, for any call: gasEstimateL1Component's three words,
 * (0, 0.1 gwei, 0). Arbitrum Sepolia charges no L1 units either. */
const ARBITRUM_SEPOLIA = 421614
const NODE_INTERFACE = getAddress('0x00000000000000000000000000000000000000c8')
const NODE_INTERFACE_CODE = '0x6305f5e10060205260606000f3'

/** `deployGas`: the gas limit of each deployment, where Anvil's estimate doesn't do. */
export async function stageTestnet(url, chainId, deployGas) {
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
      // No contract here takes constructor arguments, FlatSafeOwner included (as in flat-local.mjs).
      const data = concatHex([pin.salt, encodeDeployData({ abi, bytecode: bytecode.object })])
      const hash = await client.sendTransaction({ chain: null, account, to: manifest.deployer, data, gas: deployGas })
      if ((await client.waitForTransactionReceipt({ hash })).status !== 'success') throw new Error(`Deployment failed for ${name}`)
    }
    if (await runtime(pin.address) !== pin.runtimeKeccak256) throw new Error(`Unexpected ${name} runtime`)
  }
  await deployLean160(client, account, deployGas)
  const safe = fixture('safe-canonical.json').contracts
  for (const c of [...Object.values(safe), fixture('simulate_tx_accessor.json'), fixture('multicall3.json')]) {
    if (keccak256(c.code) !== c.codeHash) throw new Error(`Unexpected canonical code for ${c.address}`)
    await setCode(c.address, c.code)
    if (await runtime(c.address) !== c.codeHash) throw new Error(`Unexpected runtime at ${c.address}`)
  }
  await setCode(FEED, FEED_CODE)
  if (OP_STACK.has(chainId)) await setCode(ORACLE, ORACLE_CODE)
  if (chainId === ARBITRUM_SEPOLIA) await setCode(NODE_INTERFACE, NODE_INTERFACE_CODE)
  const usdc = TEST_USDC[chainId]
  const testUsdc = fixture('test-usdc.json')
  if (keccak256(testUsdc.code) !== testUsdc.codeHash) throw new Error('Unexpected TestUsdc code')
  if (usdc) await setCode(usdc, testUsdc.code)
  /** Sets `account`'s balance of the stand-in USDC, in millionths (balanceOf is slot 0). */
  const giveUsdc = (account, amount) => client.request({ method: 'anvil_setStorageAt', params: [
    usdc, keccak256(encodeAbiParameters([{ type: 'address' }, { type: 'uint256' }], [account, 0n])), toHex(amount, { size: 32 }),
  ] })
  /** The relayer's settings that name the stand-ins (accepted for a loopback RPC only). */
  const relayerEnv = {
    [`RELAYER_ETH_USD_FEED_${chainId}`]: FEED,
    ...OP_STACK.has(chainId) ? { [`RELAYER_GAS_PRICE_ORACLE_${chainId}`]: ORACLE } : {},
  }
  return { url, client, account, manifest, relayerEnv, usdc, giveUsdc }
}

/** Anvil on a free loopback port with `chainId`, staged. Kill `proc` when done. */
export async function startTestnetCopy(chainId = 84532) {
  const path = process.env.ANVIL ?? resolve(homedir(), '.foundry/bin/anvil')
  const sepolia = chainId === SEPOLIA
  const proc = spawn(existsSync(path) ? path : 'anvil', ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(chainId),
    ...sepolia ? ['--gas-limit', String(SEPOLIA_BLOCK_GAS)] : []], { stdio: ['ignore', 'pipe', 'inherit'] })
  const output = createInterface({ input: proc.stdout })
  try {
    for await (const line of output) {
      const match = /^Listening on (127\.0\.0\.1:\d+)/.exec(line)
      if (!match) continue
      const copy = await stageTestnet('http://' + match[1], chainId, sepolia ? SEPOLIA_DEPLOY_GAS : undefined)
      if (sepolia) await copy.client.request({ method: 'evm_setBlockGasLimit', params: [toHex(SEPOLIA_CALL_GAS)] })
      return { proc, ...copy }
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

async function freePort() {
  const s = createServer().listen(0, '127.0.0.1')
  await once(s, 'listening')
  const { port } = s.address()
  await new Promise(done => s.close(done))
  return port
}

/** The testnet mode of the relayer checkout in RELAYER_DIR (flat-testnet-relayer.mjs) on a copy from
 * startTestnetCopy, once its first line says it listens. Its accounts are new; the setup account
 * has ETH and test USDC to give. `settings`: RELAYER_<name>_<chain> by name. `dir` keeps its
 * database. FLAT_TESTNETS_VERBOSE=1 shows its output. */
export async function startTestnetRelayer(copy, chainId, dir, settings = {}) {
  const { RELAYER_DIR } = process.env
  if (!RELAYER_DIR) throw new Error('Set RELAYER_DIR to a relayer checkout with testnet mode.')
  const verbose = process.env.FLAT_TESTNETS_VERBOSE === '1'
  const sender = generatePrivateKey()
  const setup = generatePrivateKey()
  const feeAccount = getAddress(toHex(crypto.getRandomValues(new Uint8Array(20))))
  const setupAccount = privateKeyToAccount(setup).address
  const senderAccount = privateKeyToAccount(sender).address
  for (const address of [setupAccount, senderAccount])
    await copy.client.request({ method: 'anvil_setBalance', params: [address, toHex(parseEther('100'))] })
  await copy.giveUsdc(setupAccount, 20_000_000n)
  const port = await freePort()
  const env = {
    ...Object.fromEntries(Object.entries(process.env).filter(([k]) => !k.startsWith('RELAYER_') && !k.startsWith('VITE_'))),
    RELAYER_DIR, RELAYER_MODE: 'testnet', RELAYER_ENV_FILE: join(dir, 'no-env-file'), RELAYER_HOST: '127.0.0.1',
    RELAYER_PORT: String(port), RELAYER_DB: join(dir, 'relayer', 'relayer.sqlite'),
    [`RELAYER_RPC_${chainId}`]: copy.url, RELAYER_SENDER_KEY: sender, RELAYER_SETUP_KEY: setup, RELAYER_FEE_ACCOUNT: feeAccount,
    ...Object.fromEntries(Object.entries(settings).map(([k, v]) => [`RELAYER_${k}_${chainId}`, String(v)])),
    ...copy.relayerEnv,
  }
  const child = spawn(process.execPath, ['scripts/flat-testnet-relayer.mjs'], { env, stdio: ['ignore', 'pipe', 'pipe'] })
  child.stderr.on('data', d => { if (verbose) process.stderr.write(d) })
  const output = createInterface({ input: child.stdout })
  // Every line is read, so that its output never blocks it.
  const ready = new Promise((done, fail) => {
    output.on('line', line => {
      if (verbose) console.log('relayer: ' + line)
      if (line.startsWith('relayer on http://127.0.0.1:')) done()
    })
    output.on('close', () => fail(new Error('The relayer stopped before it listened')))
    setTimeout(() => fail(new Error('The relayer did not start in 90 s')), 90_000).unref()
  })
  try {
    await ready
  } catch (e) {
    child.kill()
    throw new Error(e.message + (verbose ? '' : ' (FLAT_TESTNETS_VERBOSE=1 shows its output)'))
  }
  return {
    url: 'http://127.0.0.1:' + port, setupAccount, senderAccount, feeAccount,
    async stop() {
      const exit = once(child, 'exit')
      child.kill('SIGTERM')
      await Promise.race([exit, new Promise(done => setTimeout(done, 5_000).unref())])
    },
  }
}

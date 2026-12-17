// A loopback Anvil with a test network's chain id (default Base Sepolia, 84532) and the code the
// flat wallet and a relayer in testnet mode pin there, at the real addresses: the seven shared flat
// contracts, deployed through the CREATE2 deployer from the compiled artifacts (their runtime hashes
// are the manifest's), and Safe's canonical contracts from e2e/safe-canonical.json and
// e2e/simulate_tx_accessor.json (anvil_setCode). Stand-ins answer what a relayer reads of the
// network besides, at addresses of their own that the relayer is told of (its local run's
// RELAYER_ETH_USD_FEED_<id> and RELAYER_GAS_PRICE_ORACLE_<id>, `relayerEnv`): an ETH/USD feed (a
// fixed price, updated now) and, on the OP Stack, a GasPriceOracle (a fixed L1 fee). Circle's test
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
import { existsSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { concatHex, createWalletClient, encodeAbiParameters, encodeDeployData, getAddress, http, keccak256, publicActions, toHex } from 'viem'

const contracts = new URL('../../contracts/', import.meta.url)
const read = path => JSON.parse(readFileSync(new URL(path, contracts), 'utf8'))
const fixture = name => JSON.parse(readFileSync(new URL(`../e2e/${name}`, import.meta.url), 'utf8'))

/** Where the stand-ins live on a local copy: nowhere a test network has code. */
const FEED = getAddress('0x000000000000000000000000000000000000feed')
const ORACLE = getAddress('0x0000000000000000000000000000000000001fee')
/** The test networks on the OP Stack, whose relayer reads an L1 fee. */
const OP_STACK = new Set([84532])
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

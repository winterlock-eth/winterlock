// Disposable local chain for the flat owner. All RPC writes go to a loopback Anvil.
import { spawn } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath } from 'node:url'
import { concatHex, createWalletClient, encodeAbiParameters, encodeDeployData, getContractAddress, http, keccak256, parseAbiParameters, publicActions, toHex } from 'viem'

const contracts = new URL('../../contracts/', import.meta.url)
const read = path => JSON.parse(readFileSync(new URL(path, contracts), 'utf8'))
const manifest = read('flat-owner.json')
const testToken = JSON.parse(readFileSync(new URL('../src/lib/flat-test-token.json', import.meta.url), 'utf8'))
const factory = '0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67'
const singleton = '0x29fcB43b46531BcA003ddC8FCB67FFE91900C762'
const multiSend = '0x9641d764fc13c8B624c04430C7356C1C7C8102e2'
const fallbackHandler = '0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99'

/** Tests only: the storage slot of a member row's stamp, for changing a
 * registration behind the wallet's back. FlatOwner keeps its rows in the
 * mapping at slot 3, and the stamp is a Row's fourth word. */
export function rowStampSlot(row) {
  const base = BigInt(keccak256(encodeAbiParameters(parseAbiParameters('uint128, uint256'), [row, 3n])))
  return toHex(base + 3n, { size: 32 })
}

export async function setupFlatLocal(url) {
  const endpoint = new URL(url)
  if (endpoint.hostname !== '127.0.0.1' || endpoint.protocol !== 'http:') throw new Error('Use a loopback Anvil URL')
  const client = createWalletClient({ transport: http(url, { fetchOptions: { redirect: 'error' } }), pollingInterval: 50 }).extend(publicActions)
  const chainId = await client.getChainId()
  const version = await client.request({ method: 'web3_clientVersion' })
  if (![31337, 31338].includes(chainId) || !/^anvil/i.test(version)) throw new Error('Only local Anvil chains 31337 and 31338 are supported')
  const [account] = await client.getAddresses()
  if (!account) throw new Error('No unlocked local gas payer')
  const { deployer } = manifest
  const runtime = async address => keccak256((await client.getCode({ address })) ?? '0x')
  if (await runtime(deployer) !== manifest.deployerRuntimeKeccak256) throw new Error('Unexpected CREATE2 deployer code')
  for (const [name, pin] of Object.entries(manifest.contracts)) {
    if (!await client.getCode({ address: pin.address })) {
      const file = name.endsWith('Profile') ? 'Profiles' : name
      const { abi, bytecode } = read(`out/${file}.sol/${name}.json`)
      const args = name === 'FlatSafeOwner' ? [manifest.profiles.leanSphincsF, manifest.implementationMaterial] : []
      const data = concatHex([pin.salt, encodeDeployData({ abi, bytecode: bytecode.object, args })])
      const hash = await client.sendTransaction({ chain: null, account, to: deployer, data })
      if ((await client.waitForTransactionReceipt({ hash })).status !== 'success') throw new Error(`Deployment failed for ${name}`)
    }
    if (await runtime(pin.address) !== pin.runtimeKeccak256) throw new Error(`Unexpected ${name} runtime`)
  }
  // Locally built Safe artifacts can have different metadata from the published release.
  // Read proxyCreationCode from this exact factory when deriving the integration Safe address.
  for (const [address, name] of [[factory, 'SafeProxyFactory'], [singleton, 'SafeL2'], [fallbackHandler, 'CompatibilityFallbackHandler'], [multiSend, 'MultiSendCallOnly']]) {
    const code = read(`lib/safe-smart-account-v1.4.1/build/forge-out/${name}.sol/${name}.json`).deployedBytecode.object
    if (!await client.getCode({ address })) await client.request({ method: 'anvil_setCode', params: [address, code] })
    if (await runtime(address) !== keccak256(code)) throw new Error(`Unexpected ${name} runtime`)
  }
  // The wallet's listed test token (src/lib/flat-tokens.ts). Its first deployment gives this
  // account the supply.
  const token = getContractAddress({ opcode: 'CREATE2', from: deployer, salt: testToken.salt, bytecode: testToken.initCode })
  if (!await client.getCode({ address: token })) {
    const hash = await client.sendTransaction({ chain: null, account, to: deployer, data: concatHex([testToken.salt, testToken.initCode]) })
    if ((await client.waitForTransactionReceipt({ hash })).status !== 'success' || !await client.getCode({ address: token }))
      throw new Error('Deployment failed for the test token')
  }
  return { url, account, client, factory, singleton, fallbackHandler, deployer, token, implementation: manifest.contracts.FlatSafeOwner.address, manifest }
}

export async function startFlatLocal(port = 0, chainId = 31337) {
  const path = process.env.ANVIL ?? resolve(homedir(), '.foundry/bin/anvil')
  const proc = spawn(existsSync(path) ? path : 'anvil', ['--host', '127.0.0.1', '--port', String(port), '--chain-id', String(chainId)], { stdio: ['ignore', 'pipe', 'inherit'] })
  const output = createInterface({ input: proc.stdout })
  try {
    for await (const line of output) {
      const match = /^Listening on (127\.0\.0\.1:\d+)/.exec(line)
      if (match) return { proc, ...await setupFlatLocal('http://' + match[1]) }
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

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { proc, url } = await startFlatLocal(8545)
  console.log(`Flat owner and the TST test token ready on ${url}. Run VITE_FLAT_WALLET=1 VITE_FLAT_RPC=${url} npm run dev for the wallet or omit VITE_FLAT_WALLET and open /#/flat for the fixture. Stop with Ctrl+C.`)
  for (const signal of ['SIGINT', 'SIGTERM']) process.once(signal, () => proc.kill())
}

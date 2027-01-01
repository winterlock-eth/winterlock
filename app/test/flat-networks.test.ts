// The flat wallet on the test networks (#273): the build flag and its routes, the endpoints, the
// pinned code of each network, and the hosted relayer's terms and refusals in plain words.
import { readFileSync } from 'node:fs'
import { type Hex, concat, getAddress, keccak256, pad, toHex, zeroHash } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { walletPins } from '../scripts/wallet-local'
import {
  FLAT_TESTNETS, TESTNET_PINS, checkTestnetCode, codeHashProbe, endpointProblem, flatNetworkName, flatRpcUrl, flatTestnets, pinProblem,
} from '../src/lib/flat-networks'
import { LEAN160_PINS } from '../src/lib/flat-lean160'
import { HOSTED_RELAYER, RelayError, flatRelayUrl, flatRelayerTerms, forgetHeldRefusals, grantFlat, heldRefusal, quoteFlat, removeFlat, retryAfterOf, sponsorFlat } from '../src/lib/flat-relay'
import { orOwnAccount, refusalText, retryText, termsText } from '../src/lib/flat-refusals'
import { MULTISEND, safeTx } from '../src/lib/safe'
import { DEFAULT_HANDLER } from '../src/lib/safe-settings'
import { PROXY_CREATION_CODE, SAFE_141, SAFE_141_CODE } from '../src/lib/solo'
import { walletRoute } from '../src/lib/wallet-route'

const testnets = { DEV: true, VITE_FLAT_NETWORKS: 'testnets' }
const safePath = (chain: number) => `/safe/${chain}/0x${'aB'.repeat(20)}`
const fetch = vi.fn<typeof globalThis.fetch>()

beforeEach(() => {
  vi.stubGlobal('fetch', fetch.mockReset())
  forgetHeldRefusals()
})
afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
  vi.useRealTimers()
})

describe('the build flag', () => {
  it('opens the ordinary wallet on the three test networks only, in development, without a local chain', () => {
    expect(flatTestnets(testnets)).toBe(true)
    expect(flatTestnets({ ...testnets, DEV: false })).toBe(false)
    expect(flatTestnets({ DEV: true })).toBe(false)
    for (const path of ['/', '/settings', '/install', '/setup/start/create'])
      expect(walletRoute(path, testnets, true)).toBe('ordinary')
    for (const chain of FLAT_TESTNETS) for (const tail of ['send', 'receive', 'activity', 'token/native'])
      expect(walletRoute(`${safePath(chain)}/${tail}`, testnets, true)).toBe('ordinary')
    for (const path of ['/flat', '/flat/chains', '/flat/guardian', '/setup/start/phone', `${safePath(31337)}/send`, `${safePath(8453)}/send`, `${safePath(1)}/receive`])
      expect(walletRoute(path, testnets, true)).toBeNull()
    for (const env of [
      { ...testnets, DEV: false }, { ...testnets, VITE_FLAT_NETWORKS: 'mainnets' }, { ...testnets, VITE_FLAT_RPC: 'http://127.0.0.1:8545' },
      { ...testnets, VITE_FLAT_GUARDIAN_MODE: '1' }, { ...testnets, VITE_FLAT_RELAYER: 'http://relayer.example' },
      { ...testnets, VITE_FLAT_RELAYER: 'https://a@relayer.example' }, { ...testnets, VITE_FLAT_RELAYER: 'https://relayer.example/api' },
    ]) expect(walletRoute('/', env, true)).toBeNull()
    // the fixture's routes don't open, and the build needs the browser wallet's pins
    expect(walletRoute('/', testnets, false)).toBeNull()
    for (const relayer of ['https://relayer.example', 'http://127.0.0.1:8547'])
      expect(walletRoute('/', { ...testnets, VITE_FLAT_RELAYER: relayer }, true)).toBe('ordinary')
  })

  it('builds only as a development wallet with checked endpoints, and pins Safe’s canonical release', () => {
    const env = { VITE_FLAT_WALLET: '1', VITE_FLAT_NETWORKS: 'testnets' }
    expect(walletPins(env, 'development')).toEqual(SAFE_141_CODE)
    expect(walletPins({ ...env, VITE_FLAT_RELAYER: 'http://127.0.0.1:8547', VITE_FLAT_RPC_84532: 'http://127.0.0.1:8545' }, 'development')).toEqual(SAFE_141_CODE)
    expect(walletPins({ ...env, VITE_FLAT_RPC_421614: 'https://rpc.example/key' }, 'development')).toEqual(SAFE_141_CODE)
    expect(() => walletPins({ VITE_FLAT_NETWORKS: 'testnets' }, 'development')).toThrow('VITE_FLAT_WALLET')
    expect(() => walletPins({ VITE_FLAT_NETWORKS: 'testnets' }, 'production')).toThrow('VITE_FLAT_WALLET')
    for (const [change, mode] of [
      [{}, 'production'], [{ NODE_ENV: 'production' }, 'development'], [{ MAINNETS_ON: '8453' }, 'development'],
      [{ CHAINS_ON: '84532' }, 'development'], [{ RELAYER_URL: 'https://relayer.example' }, 'development'],
      [{ VITE_FLAT_NETWORKS: 'all' }, 'development'], [{ VITE_FLAT_RPC: 'http://127.0.0.1:8545' }, 'development'],
      [{ VITE_FLAT_RELAYER: 'http://relayer.example' }, 'development'], [{ VITE_FLAT_RELAYER: 'https://relayer.example/x' }, 'development'],
      [{ VITE_FLAT_RPC_84532: 'http://rpc.example' }, 'development'], [{ VITE_FLAT_RPC_84532: 'https://u:p@rpc.example' }, 'development'],
      [{ VITE_FLAT_RPC_8453: 'https://mainnet.base.org' }, 'development'],
    ] as const) expect(() => walletPins({ ...env, ...change }, mode), JSON.stringify(change)).toThrow()
  })

  it('names the network on the screens', () => {
    expect(flatNetworkName(84532)).toBe('Base Sepolia')
    expect(flatNetworkName(421614)).toBe('Arbitrum Sepolia')
    expect(flatNetworkName(11155111)).toBe('Sepolia')
    expect(flatNetworkName(31337)).toBe('Local Anvil · chain 31337')
  })
})

describe('endpoints', () => {
  it('reads each network through its public RPC unless a development override names another', () => {
    expect(flatRpcUrl(84532)).toBe('https://sepolia.base.org')
    expect(flatRpcUrl(421614)).toBe('https://sepolia-rollup.arbitrum.io/rpc')
    expect(flatRpcUrl(11155111)).toBe('https://ethereum-sepolia-rpc.publicnode.com')
    vi.stubEnv('VITE_FLAT_RPC_84532', 'http://127.0.0.1:9545')
    expect(flatRpcUrl(84532)).toBe('http://127.0.0.1:9545')
    expect(() => flatRpcUrl(84532, 'http://rpc.example')).toThrow('not https')
    expect(() => flatRpcUrl(84532, 'https://u:p@rpc.example')).toThrow('credentials')
    expect(() => flatRpcUrl(8453)).toThrow('test networks')
    expect(() => flatRpcUrl(31337)).toThrow('test networks')
    expect(endpointProblem('https://rpc.example/v2/key')).toBeNull()
    expect(endpointProblem('http://localhost:8545')).toBe('it is not https')
  })

  it('takes the hosted relayer by default on the test networks, and an override only as an https or loopback origin', () => {
    expect(flatRelayUrl('', true)).toBe(HOSTED_RELAYER)
    expect(flatRelayUrl(undefined, true)).toBe(HOSTED_RELAYER)
    expect(HOSTED_RELAYER).toBe('https://relayer.offbearin.gs')
    expect(flatRelayUrl('https://relayer.example', true)).toBe('https://relayer.example')
    expect(flatRelayUrl('http://127.0.0.1:8547', true)).toBe('http://127.0.0.1:8547')
    for (const bad of ['http://relayer.example', 'https://relayer.example/api', 'https://a@relayer.example', 'https://relayer.example?x=1', 'ftp://relayer.example'])
      expect(() => flatRelayUrl(bad, true), bad).toThrow('https origin')
    // the local wallet is unchanged: loopback only, and none means direct sends
    expect(flatRelayUrl('', false)).toBeUndefined()
    expect(() => flatRelayUrl('https://relayer.example', false)).toThrow('local relayer')
  })
})

describe('pinned code', () => {
  it('pins the seven shared flat contracts, the 160 type’s two, the deployer and Safe’s canonical v1.4.1 release', () => {
    const named = new Map(TESTNET_PINS.map(p => [p.address, p.codeHash]))
    expect(named.get(getAddress(manifest.deployer))).toBe(manifest.deployerRuntimeKeccak256)
    expect(Object.keys(manifest.contracts)).toHaveLength(7)
    for (const c of Object.values(manifest.contracts)) expect(named.get(getAddress(c.address))).toBe(c.runtimeKeccak256)
    expect(named.get(SAFE_141.singletonL2)).toBe(SAFE_141_CODE.SafeL2)
    expect(named.get(SAFE_141.factory)).toBe(SAFE_141_CODE.SafeProxyFactory)
    expect(named.get(SAFE_141.fallbackHandler)).toBe(SAFE_141_CODE.CompatibilityFallbackHandler)
    expect(named.get(MULTISEND.address)).toBe(MULTISEND.codeHash)
    for (const p of LEAN160_PINS) expect(named.get(p.address)).toBe(p.codeHash)
    expect(TESTNET_PINS).toHaveLength(14)
    expect(TESTNET_PINS.some(p => p.address.toLowerCase() === '0xca11bde05977b3631167028862be2a173976ca11')).toBe(false)
  })

  it('agrees with the app’s other pins and with the canonical code the exercise stages', () => {
    expect(SAFE_141_CODE.MultiSendCallOnly).toBe(MULTISEND.codeHash)
    expect(SAFE_141_CODE.CompatibilityFallbackHandler).toBe(DEFAULT_HANDLER['1.4.1'].codeHash)
    // the proxy's runtime: the 171 bytes its creation code copies from offset 0x119
    const runtime = toHex(Buffer.from(PROXY_CREATION_CODE.slice(2), 'hex').subarray(0x119, 0x119 + 0xab))
    expect(keccak256(runtime)).toBe(SAFE_141_CODE.SafeProxy)
    const staged = JSON.parse(readFileSync(new URL('../e2e/safe-canonical.json', import.meta.url), 'utf8'))
    for (const [name, c] of Object.entries<{ address: string; codeHash: Hex; code: Hex }>(staged.contracts)) {
      expect(keccak256(c.code), name).toBe(c.codeHash)
      const pin = TESTNET_PINS.find(p => p.address === getAddress(c.address))
      if (pin) expect(pin.codeHash, name).toBe(c.codeHash)
    }
  })

  it('checks the chain id and every pin in one call, and names what differs', async () => {
    const answer = (chain: number, hashes: Hex[]) => concat([pad(toHex(chain)), ...hashes])
    const good = TESTNET_PINS.map(p => p.codeHash)
    expect(pinProblem(84532, answer(84532, good))).toBeNull()
    expect(pinProblem(84532, answer(8453, good))).toBe('The RPC for Base Sepolia is on chain 8453. The wallet won’t sign or send there.')
    const verifier = TESTNET_PINS.findIndex(p => p.name === 'LeanSphincsFVerifier')
    const missing = good.map((h, i) => (i === verifier ? zeroHash : h))
    expect(pinProblem(421614, answer(421614, missing))).toBe(
      `Arbitrum Sepolia doesn’t have the expected LeanSphincsFVerifier at ${TESTNET_PINS[verifier].address}. The wallet won’t sign or send there.`)
    const two = good.map((h, i) => (i === 0 || i === good.length - 1 ? keccak256('0x00') : h))
    expect(pinProblem(11155111, answer(11155111, two))).toMatch(/^Sepolia doesn’t have the expected CREATE2 deployer at 0x4e59.* \(and 1 more\)\./)
    expect(pinProblem(84532, '0x')).toMatch('answered the code check wrongly')
    const call = vi.fn(async ({ data }: { data: Hex }) => {
      expect(data).toBe(codeHashProbe(TESTNET_PINS.map(p => p.address)))
      return { data: answer(84532, missing) }
    })
    await expect(checkTestnetCode({ call }, 84532)).rejects.toThrow('LeanSphincsFVerifier')
    expect(call).toHaveBeenCalledTimes(1)
  })

  it('probes with CHAINID and EXTCODEHASH words only', () => {
    const a = getAddress(toHex(0xaa, { size: 20 }))
    const b = getAddress(toHex(0xbb, { size: 20 }))
    expect(codeHashProbe([a, b])).toBe(
      `0x46600052` + `73${a.slice(2).toLowerCase()}3f61002052` + `73${b.slice(2).toLowerCase()}3f61004052` + `6100606000f3`)
  })
})

describe('the hosted relayer’s answers', () => {
  const time = (d: Date) => d.toISOString().slice(11, 16)
  const now = Date.parse('2026-12-15T21:30:00Z')

  it('says each refusal in short, plain words', () => {
    const say = (status: number, code?: string, extra: Record<string, unknown> = {}, retryAfter?: number, error?: string) =>
      refusalText({ status, code, extra, retryAfter, error }, 'Base Sepolia', { now, time })
    expect(say(429, 'setup_daily_cap', { chainId: 84532, perDay: 10, resetsAt: '2026-12-16T00:00:00.000Z' }, 9000))
      .toBe('Today’s free setups on Base Sepolia are used up. They reset at 00:00 your time.')
    expect(say(429, 'setup_daily_cap', {}, 3600)).toBe('Today’s free setups on Base Sepolia are used up. They reset at 22:30 your time.')
    expect(say(403, 'setup_off')).toBe('The relayer doesn’t set up wallets on Base Sepolia.')
    expect(say(503, 'chain_not_served', {}, 30)).toBe('The relayer doesn’t serve Base Sepolia right now. Try again in 30 seconds.')
    expect(say(503, 'setup_pending', {}, 30)).toBe('Your last request was sent and isn’t confirmed yet. Try again in 30 seconds.')
    expect(say(503, 'setup_overtaken', { chainId: 84532 }, 30)).toBe('Another transaction changed your wallet first, so this one failed. Try again in 30 seconds.')
    expect(say(429, 'removal_failed_often', { chainId: 84532, resetsAt: '2026-12-16T00:00:00.000Z' }, 9000)).toBe('Too many removals for this wallet failed today. Try again after 00:00 your time.')
    // the relayer's daily limits on free management calls: a removal can always go out from the own account
    expect(say(429, 'removals_daily_cap', { chainId: 84532, resetsAt: '2026-12-16T00:00:00.000Z' }, 9000))
      .toBe('The relayer sends no more free key removals on Base Sepolia today. Try again after 00:00 your time, or send it from your own account.')
    expect(say(429, 'changes_daily_cap', { chainId: 84532, resetsAt: '2026-12-16T00:00:00.000Z' }, 9000))
      .toBe('The relayer sends no more free changes of recovery words on Base Sepolia today. Try again after 00:00 your time.')
    expect(orOwnAccount('Try again after 00:00 your time.')).toBe('Try again after 00:00 your time, or send it from your own account.')
    expect(say(503, 'setup_not_sent', {}, 30)).toBe('The relayer couldn’t send your request. Try again in 30 seconds.')
    expect(say(413, 'setup_too_large')).toBe('This setup is too large for the relayer.')
    expect(say(422, 'setup_too_much_gas')).toBe('This setup needs more gas than the relayer allows on Base Sepolia.')
    expect(say(422, undefined, {}, undefined, 'Invalid flat member or device')).toBe('The relayer found this request invalid (Invalid flat member or device).')
    expect(say(400, undefined, {}, undefined, 'this relayer doesn\'t serve chain 1; it serves 84532.')).toBe('The relayer can’t take this request (this relayer doesn\'t serve chain 1; it serves 84532).')
    expect(say(429, 'rate_limited', {}, 60)).toBe('Too many requests to the relayer. Try again in a minute.')
    expect(say(413, 'too_large')).toBe('This request is too large for the relayer.')
    expect(say(400, 'not_json')).toBe('The relayer couldn’t read the request.')
    expect(say(503, 'busy_new_safes', {}, 60)).toBe('The relayer is busy. Try again in a minute.')
    expect(say(503, 'busy_node_calls', {}, 60)).toBe('The relayer is busy. Try again in a minute.')
    expect(say(503, 'node_failed', {}, 30)).toBe('The relayer’s connection to Base Sepolia failed. Try again in 30 seconds.')
    expect(say(409, 'queue_nonce_used', {}, undefined, 'nonce 3 is used')).toBe('The relayer’s queue doesn’t take this transaction (nonce 3 is used).')
    for (const code of ['queue_signature_too_large', 'queue_data_too_large', 'signatures_too_large'])
      expect(say(413, code)).toBe('This transaction is too large for the relayer.')
    expect(say(422, 'queue_nonce_ahead')).toBe('The relayer doesn’t take a transaction this far ahead of the Safe’s nonce.')
    expect(say(422, 'too_many_owners')).toBe('The relayer doesn’t serve a Safe with this many owners.')
    expect(say(507, 'queue_new_safes_full')).toBe('The relayer’s queue is full. Try again later.')
    expect(say(507, 'queue_full')).toBe('The relayer’s queue is full. Try again later.')
    expect(say(429, 'waiting_per_safe')).toBe('This Safe already has transactions waiting at the relayer. Wait until they are sent.')
    expect(say(500, undefined, {}, undefined, 'the relayer failed on this request')).toBe('The relayer refused the request (the relayer failed on this request).')
    expect(say(503)).toBe('The relayer is unavailable. Try again shortly.')
    expect(retryText(600, { now, time })).toBe('Try again in 10 minutes.')
    expect(retryText(7200, { now, time })).toBe('Try again after 23:30 your time.')
  })

  it('reads whether a network is served, its free setups left today and what a new wallet gets', async () => {
    const setups = { perDay: 10, leftToday: 7, resetsAt: '2026-12-16T00:00:00.000Z' }
    const chains = [
      { chainId: 84532, name: 'Base Sepolia', currencies: { USDC: '0x036CbD53842c5426634e7929541eC2318f3dCF7e', ETH: null }, served: true,
        freeSetups: true, setups, grant: { usdc: '2000000', perDay: 5, leftToday: 5, eth: { wei: '2500000000000000', perDay: 5, leftToday: 5 } } },
      { chainId: 421614, name: 'Arbitrum Sepolia', currencies: { ETH: null }, served: false, notServed: 'shared contracts missing: FlatSafeOwner' },
      // first ETH only: no usdc and none of its counts
      { chainId: 11155111, name: 'Sepolia', currencies: { ETH: null }, served: true, freeSetups: true, setups,
        grant: { eth: { wei: '2500000000000000', perDay: 20, leftToday: 20 } } },
    ]
    fetch.mockImplementation(async () => Response.json({ mode: 'testnet', chains, feeAccount: toHex(3, { size: 20 }), accounts: {} }))
    const base = await flatRelayerTerms(84532, 'https://relayer.example')
    expect(base).toEqual({ served: true, setups, grant: {
      usdc: { amount: 2_000_000n, perDay: 5, leftToday: 5 }, eth: { amount: 2_500_000_000_000_000n, perDay: 5, leftToday: 5 },
    } })
    expect(termsText(base, 'Base Sepolia', { now, time })).toEqual({ open: true, lines: [
      'Setup is free: 7 of 10 left today on Base Sepolia.', 'A new wallet comes with 0.0025 test ETH for fees and 2 test USDC (5 left today).',
    ] })
    const sepolia = await flatRelayerTerms(11155111, 'https://relayer.example')
    expect(sepolia).toEqual({ served: true, setups, grant: { eth: { amount: 2_500_000_000_000_000n, perDay: 20, leftToday: 20 } } })
    expect(termsText(sepolia, 'Sepolia').lines).toEqual([
      'Setup is free: 7 of 10 left today on Sepolia.', 'A new wallet comes with 0.0025 test ETH for fees (20 left today).',
    ])
    const arb = await flatRelayerTerms(421614, 'https://relayer.example')
    expect(arb).toEqual({ served: false, reason: 'shared contracts missing: FlatSafeOwner' })
    expect(termsText(arb, 'Arbitrum Sepolia')).toEqual({ open: false, lines: ['The relayer doesn’t serve Arbitrum Sepolia right now.'] })
    expect(fetch.mock.calls.every(([url, init]) => url === 'https://relayer.example/' && init?.redirect === 'error' && init.credentials === 'omit')).toBe(true)

    // a USDC first balance alone, as before first ETH; malformed amounts are left out
    fetch.mockImplementation(async () => Response.json({ mode: 'testnet', feeAccount: toHex(3, { size: 20 }), chains: [
      { chainId: 84532, served: true, freeSetups: true, setups, grant: { usdc: '2000000', perDay: 5, leftToday: 3 } },
      { chainId: 421614, served: true, freeSetups: true, setups, grant: { usdc: 2, eth: { wei: '-1', perDay: 5, leftToday: 5 } } },
      { chainId: 11155111, served: true, freeSetups: true, setups, grant: { eth: null } },
    ] }))
    const usdcOnly = await flatRelayerTerms(84532, 'https://relayer.example')
    expect(usdcOnly.grant).toEqual({ usdc: { amount: 2_000_000n, perDay: 5, leftToday: 3 } })
    expect(termsText(usdcOnly, 'Base Sepolia').lines[1]).toBe('A new wallet comes with 2 test USDC (3 left today).')
    expect(await flatRelayerTerms(421614, 'https://relayer.example')).toEqual({ served: true, setups })
    expect(await flatRelayerTerms(11155111, 'https://relayer.example')).toEqual({ served: true, setups })
    expect(termsText({ served: true, setups }, 'Sepolia').lines).toEqual(['Setup is free: 7 of 10 left today on Sepolia.'])
  })

  it('says how much of each first balance is left today, and when the ETH for fees is given out', () => {
    const setups = { perDay: 10, leftToday: 7, resetsAt: '2026-12-16T00:00:00.000Z' }
    const usdc = (leftToday: number) => ({ amount: 2_000_000n, perDay: 5, leftToday })
    const eth = (leftToday: number, amount = 3_500_000_000_000_000n) => ({ amount, perDay: 5, leftToday })
    const lines = (grant: NonNullable<Parameters<typeof termsText>[0]['grant']>) => termsText({ served: true, setups, grant }, 'Arbitrum Sepolia').lines.slice(1)
    expect(lines({ usdc: usdc(3), eth: eth(5) })).toEqual(['A new wallet comes with 0.0035 test ETH for fees (5 left today) and 2 test USDC (3 left today).'])
    expect(lines({ usdc: usdc(0), eth: eth(2) })).toEqual(['A new wallet comes with 0.0035 test ETH for fees (2 left today).', 'No test USDC is left for new wallets today.'])
    expect(lines({ usdc: usdc(4), eth: eth(0) })).toEqual(['A new wallet comes with 2 test USDC (4 left today).', 'No test ETH is left for new wallets today: the wallet needs ETH for its fees.'])
    expect(lines({ usdc: usdc(0), eth: eth(0) })).toEqual(['No test ETH or USDC is left for new wallets today: the wallet needs ETH for its fees.'])
    expect(lines({ eth: eth(0) })).toEqual(['No test ETH is left for new wallets today: the wallet needs ETH for its fees.'])
    // a zero amount is no first balance
    expect(lines({ usdc: { amount: 0n, perDay: 5, leftToday: 5 }, eth: eth(5, 0n) })).toEqual([])
    // the day's free setups used up: that alone
    expect(termsText({ served: true, setups: { ...setups, leftToday: 0 }, grant: { eth: eth(5) } }, 'Base Sepolia', { now, time }))
      .toEqual({ open: false, lines: ['Today’s free setups on Base Sepolia are used up. They reset at 00:00 your time.'] })
    expect(termsText({ served: true }, 'Sepolia').lines).toEqual(['The relayer doesn’t set up wallets on Sepolia.'])
  })

  it('honours Retry-After: the same request waits, without reaching the relayer or signing', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://relayer.example')
    vi.useFakeTimers({ toFake: ['Date'] })
    vi.setSystemTime(now)
    const resetsAt = '2026-12-16T00:00:00.000Z'
    // as a page of another origin sees it: Retry-After isn't exposed, resetsAt is in the body
    fetch.mockResolvedValueOnce(Response.json(
      { error: 'the free setups on Base Sepolia for today (1) are used up', code: 'setup_daily_cap', chainId: 84532, perDay: 1, resetsAt },
      { status: 429 }))
    const word = toHex(7, { size: 32 })
    const setup = { chainId: 84532, owner: getAddress(toHex(1, { size: 20 })), safe: getAddress(toHex(2, { size: 20 })), manager: word, device: word, deadline: '1765900000', grant: word, possession: word }
    const refused = await sponsorFlat('https://relayer.example', setup).catch(e => e)
    expect(refused).toBeInstanceOf(RelayError)
    expect(refused.status).toBe(429)
    expect(refused.code).toBe('setup_daily_cap')
    expect(refused.message).toMatch(/^Today’s free setups on Base Sepolia are used up\. They reset at \d\d:\d\d your time\.$/)
    // enroll asks this before any key signs (flat-owner.ts)
    expect(() => heldRefusal('/flat/setup', true, 84532)).toThrow(refused.message)
    await expect(sponsorFlat('https://relayer.example', setup)).rejects.toThrow(refused.message)
    expect(fetch).toHaveBeenCalledTimes(1)
    // another network, or the same one after the reset, asks again
    expect(() => heldRefusal('/flat/setup', true, 421614)).not.toThrow()
    vi.setSystemTime(now + 9001 * 1000)
    expect(() => heldRefusal('/flat/setup', true, 84532)).not.toThrow()
  })

  it('sends a team Safe’s key grant as S1 takes it, checks the answer, and holds it with the day’s setups', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://relayer.example')
    vi.useFakeTimers({ toFake: ['Date'] })
    vi.setSystemTime(now)
    const word = toHex(7, { size: 32 })
    const g = { chainId: 11155111, owner: getAddress(toHex(1, { size: 20 })), safe: getAddress(toHex(2, { size: 20 })), manager: word, row: '18446744073709551618', device: word, deadline: '1765900000', grant: word, possession: word }
    const answer = { chainId: g.chainId, owner: g.owner, safe: g.safe, row: g.row, device: g.device }
    const hash = toHex(9, { size: 32 })
    fetch.mockResolvedValueOnce(Response.json({ ...answer, txHash: hash }))
    expect(await grantFlat('https://relayer.example', g)).toBe(hash)
    const [url, init] = fetch.mock.calls[0]
    expect([url, init?.method, JSON.parse(String(init?.body))]).toEqual(['https://relayer.example/flat/grant', 'POST', g])
    // the row already holds this key
    fetch.mockResolvedValueOnce(Response.json({ ...answer, txHash: null }))
    expect(await grantFlat('https://relayer.example', g)).toBeNull()
    fetch.mockResolvedValueOnce(Response.json({ ...answer, row: '18446744073709551619', txHash: hash }))
    await expect(grantFlat('https://relayer.example', g)).rejects.toThrow('The relayer returned a different grant.')
    // grants and setups share the day's cap: a grant's refusal holds both, before any key signs
    fetch.mockResolvedValueOnce(Response.json({ error: 'used up', code: 'setup_daily_cap', resetsAt: '2026-12-16T00:00:00.000Z' }, { status: 429 }))
    const refused = await grantFlat('https://relayer.example', g).catch(e => e)
    expect(refused.code).toBe('setup_daily_cap')
    expect(() => heldRefusal('/flat/setup', true, 11155111)).toThrow(refused.message)
    expect(() => heldRefusal('/flat/grant', true, 11155111)).toThrow(refused.message)
    expect(fetch).toHaveBeenCalledTimes(4)
  })

  it('sends an overtaken request again, the same bytes after its Retry-After, at most three times', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://relayer.example')
    vi.useFakeTimers({ toFake: ['Date', 'setTimeout'] })
    vi.setSystemTime(now)
    const [word, hash] = [toHex(7, { size: 32 }), toHex(9, { size: 32 })]
    const removal = { chainId: 84532, owner: getAddress(toHex(1, { size: 20 })), manager: word, rows: ['1', '2'], deadline: '1765900000', proofs: [word, word] }
    const overtaken = (seconds = 30) => Response.json({ error: 'overtaken', code: 'setup_overtaken', chainId: 84532 }, { status: 503, headers: { 'retry-after': String(seconds) } })
    const done = () => Response.json({ chainId: 84532, owner: removal.owner, rows: removal.rows, txHash: hash })
    const run = async (answers: Response[], again?: () => void) => {
      fetch.mockReset()
      for (const a of answers) fetch.mockResolvedValueOnce(a)
      const at: number[] = []
      const result = removeFlat('https://relayer.example', removal, again && (() => { at.push(Date.now()); again() })).catch(e => e)
      await vi.runAllTimersAsync()
      return { result: await result, at, bodies: fetch.mock.calls.map(([, init]) => String(init?.body)) }
    }
    const again = vi.fn()
    const twice = await run([overtaken(), overtaken(), done()], again)
    expect(twice.result).toBe(hash)
    expect(again).toHaveBeenCalledTimes(2)
    expect(twice.bodies).toEqual(Array(3).fill(JSON.stringify(removal)))
    expect(twice.at[1] - twice.at[0]).toBeGreaterThanOrEqual(30_000)
    // no end to it: the refusal, and the next request waits
    const endless = await run(Array.from({ length: 5 }, () => overtaken()), again)
    expect(endless.result).toMatchObject({ status: 503, code: 'setup_overtaken' })
    expect(endless.bodies).toHaveLength(4)
    expect(() => heldRefusal('/flat/remove', true, 84532)).toThrow('Another transaction changed your wallet first')
    forgetHeldRefusals()
    // another refusal, a long wait, and a caller that reads nothing on chain: not again
    const other = Response.json({ error: 'busy', code: 'setup_pending' }, { status: 503, headers: { 'retry-after': '30' } })
    for (const [answer, told] of [[other, again], [overtaken(3600), again], [overtaken(), undefined]] as const) {
      expect((await run([answer, done()], told)).bodies).toHaveLength(1)
      forgetHeldRefusals()
    }
  })

  it('takes Retry-After from the header, else from the refusal or the relayer’s documented waits', () => {
    expect(retryAfterOf('120', 429, 'rate_limited', {}, now)).toBe(120)
    expect(retryAfterOf(new Date(now + 90_000).toUTCString(), 503, 'node_failed', {}, now)).toBe(90)
    // a page of another origin can't read the header unless the relayer exposes it
    expect(retryAfterOf(null, 429, 'setup_daily_cap', { resetsAt: '2026-12-16T00:00:00.000Z' }, now)).toBe(9000)
    expect(retryAfterOf(null, 429, 'removal_failed_often', { resetsAt: '2026-12-16T00:00:00.000Z' }, now)).toBe(9000)
    expect(retryAfterOf(null, 429, 'removals_daily_cap', { resetsAt: '2026-12-16T00:00:00.000Z' }, now)).toBe(9000)
    expect(retryAfterOf(null, 429, 'changes_daily_cap', { resetsAt: '2026-12-16T00:00:00.000Z' }, now)).toBe(9000)
    expect(retryAfterOf(null, 429, 'rate_limited', {}, now)).toBe(60)
    expect(retryAfterOf(null, 503, 'busy_node_calls', {}, now)).toBe(60)
    expect(retryAfterOf(null, 503, 'setup_pending', {}, now)).toBe(30)
    expect(retryAfterOf(null, 422, undefined, {}, now)).toBeUndefined()
    expect(retryAfterOf(null, 409, 'queue_nonce_used', {}, now)).toBeUndefined()
  })

  it('refuses a payment where the relayer doesn’t serve the network now', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://relayer.example')
    const chains = [{ chainId: 84532, name: 'Base Sepolia', currencies: { ETH: null }, served: false, notServed: 'not checked yet' }]
    fetch.mockResolvedValueOnce(Response.json({ mode: 'testnet', chains, feeAccount: toHex(3, { size: 20 }) }))
    const wallet = { safe: getAddress(toHex(1, { size: 20 })), owner: getAddress(toHex(2, { size: 20 })), registration: toHex(4, { size: 32 }), balance: 10n ** 18n, nonce: 0n }
    await expect(quoteFlat(84532, wallet, safeTx({ to: getAddress(toHex(5, { size: 20 })), value: 1n, nonce: 0n })))
      .rejects.toThrow('The relayer doesn’t take payments on Base Sepolia right now.')
    expect(fetch).toHaveBeenCalledTimes(1)
  })

  it('keeps a lost relayer answer from becoming a second write', async () => {
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://relayer.example')
    fetch.mockResolvedValueOnce(new Response('<html>bad gateway</html>', { status: 502 }))
    const word = toHex(7, { size: 32 })
    const setup = { chainId: 84532, owner: getAddress(toHex(1, { size: 20 })), safe: getAddress(toHex(2, { size: 20 })), manager: word, device: word, deadline: '1765900000', grant: word, possession: word }
    await expect(sponsorFlat('https://relayer.example', setup)).rejects.toThrow('The relayer refused the request (502).')
    expect(fetch).toHaveBeenCalledTimes(1)
  })
})

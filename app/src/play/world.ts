// The play page's sample data: one owner whose admin key is on a phone, this browser's key in slot 1
// and another browser's in slot 2, a team Safe (2 of 3) holding ETH, USDC and WETH with two transfers
// waiting (ETH to bob.eth, USDC to carol.eth), and the member's own Winterlock Wallet, funded, not
// created yet. Bob and Carol have ENS names and are in the address book; Dave has an ENS name
// only. The team Safe's other two owners are ordinary keys: the proposer has sent transactions, the
// third owner none, and Safe's service holds no signature of either (what lib/safe-check.ts reads);
// `history` gives the team Safe a past there for Activity, `walletSwap` the Winterlock Wallet a
// swap through the sample site. A second team Safe has the same three owners, all of whom must
// sign (3 of 3), so the check finds it protected; it has no past at Safe's service. Five more Safes
// don't list the member's signer, for the join's not-listed panel: of ordinary keys (2 of 2, 2 of
// 3), with a teammate's Winterlock signer (2 of 3 not protected, 3 of 3 protected), and one not of
// Safe's official contracts (NOT_LISTED). The chain, the
// relayer and Safe's service are the unit tests' stand-ins (#62), in this page's memory, with USDC,
// WETH, a USDT, a token no price list names (FROST) and ENS's resolver as contracts on the chain
// (and, in the states that have them, three tokens that look like spam, spamTokens, one of a huge
// supply, SHIB, shibIn, and six more for a Safe of many tokens, moreTokens); ENS's resolver also
// answers the names Send looks up (FORWARD), and a stand-in of Coinbase's gateway those kept offchain;
// DefiLlama's price API answers from fixed prices as it would on mainnet (MAINNET_PRICES), though
// the app asks it only in the states that price the chain as Ethereum is (pricedAsMainnet); every
// other address on the network is refused. Two more chains stand in for a build of mainnets' OP
// Mainnet and Arbitrum One (#195), read straight through their own ctx, empty until a state puts
// something there. Everything is fixed, so each visit to a state looks the same.

import { type Address, type Hex, concat, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, hexToBigInt, isAddressEqual, keccak256, padHex, parseAbi, parseEther, parseUnits, size, slice, toBytes, toEventSelector, toFunctionSelector, toHex } from 'viem'
import { privateKeyToAccount } from 'viem/accounts'
import { type CallHandler, ChainStandIn, type Endpoint, revert, safeTxHashOf, stubNetwork } from '../../test/chain-stand-in'
import { type PriceData, PriceStandIn } from '../../test/price-stand-in'
import { type EnsEntry, ensStandIn } from '../../test/ens-stand-in'
import { QueueStandIn, RelayerStandIn, listing } from '../../test/queue-stand-in'
import { noteTokens } from '../lib/held-tokens'
import { PRICED } from '../lib/prices'
import { STAND_IN_LOGOS } from '../lib/token-logos'
import { addSafe } from '../lib/admin-join'
import { ETH_LOG_SIMULATE, WETH as WETHS } from '../lib/balance-changes'
import { ENS_RESOLVER, ETH_REGISTRAR } from '../lib/ens'
import { putBookEntry } from '../lib/recipients'
import { ownerChangeData } from '../lib/owner-calls'
import { chainById } from '../lib/chains'
import { chooseSafe } from '../lib/current'
import { ADMIN_KEYS, type AdminDeviceRecord, type KeyRef, putOp, putSetting, putTree, treeId, writeStrict } from '../lib/db'
import { type SafeTx, safeTx, toService } from '../lib/safe'
import { SAFE_141, soloSafe } from '../lib/solo'
import { createVault } from '../lib/vault'
import { VERIFIER_F, ownerOf, standInCore } from './core'

/** The password of the play page's browser. */
export const PASSWORD = 'play password'
export const CHAIN = 11155111

const fixed = (label: string): Hex => keccak256(toBytes(`winterlock play: ${label}`))
const address = (label: string): Address => getAddress(slice(fixed(label), 12))

export const FIRST_ADMIN: KeyRef = { verifier: VERIFIER_F, key: fixed('admin key') }
export const OWNER = ownerOf(FIRST_ADMIN.verifier, FIRST_ADMIN.key)
/** This browser's key (slot 1) and another browser's (slot 2). */
const KEY = fixed('this browser’s key')
const OTHER_KEY = fixed('another browser’s key')
/** The Safe's other two owners: ordinary accounts. The first proposed the waiting transfer. */
export const PROPOSER = privateKeyToAccount(fixed('proposer'))
/** The transactions the proposer has sent: its transaction count on the chain. */
export const PROPOSER_SENT = 4
export const THIRD_OWNER = address('third owner')
export const SAFE = address('team safe')
/** A second team Safe of the same three owners, 3 of 3: a Winterlock signer must sign. */
export const ALL_SIGN_SAFE = address('second team safe')
/** A teammate's Winterlock signer, hash-based keys only, and an ordinary key with no transaction. */
const TEAMMATE_ADMIN: KeyRef = { verifier: VERIFIER_F, key: fixed('teammate admin key') }
export const TEAMMATE = ownerOf(TEAMMATE_ADMIN.verifier, TEAMMATE_ADMIN.key)
export const FOURTH_OWNER = address('fourth owner')
/** Safes that don't list the member's signer: the proposer's and the third owner's, 2 of 2; with the
 * fourth owner's, 2 of 3; the teammate's with the third and fourth owners', 2 of 3; the teammate's
 * with the proposer's and the third owner's, 3 of 3; and the proposer's and the third owner's, 2 of
 * 2, its singleton not Safe's. */
export const NOT_LISTED = {
  keys: address('keys safe'),
  threeKeys: address('three keys safe'),
  teammate: address('teammate safe'),
  teammateAllSign: address('teammate all-sign safe'),
  unofficial: address('unofficial safe'),
}
export const WALLET = soloSafe(OWNER)
/** The people the sample data pays, each with an ENS name, and in the address book; Dave, who pays
 * the team Safe, has an ENS name and isn't in the address book. */
export const BOB = address('bob')
export const CAROL = address('carol')
export const DAVE = address('dave')
const NAMES: Record<string, string> = { [BOB.toLowerCase()]: 'bob.eth', [CAROL.toLowerCase()]: 'carol.eth', [DAVE.toLowerCase()]: 'dave.eth' }

/** The gateway of names ending in cb.id, as their resolver names it; the play page answers it. */
const COINBASE_GATEWAY = 'https://api.coinbase.com/api/v1/subdomain/resolver/resolveSubdomain/{sender}/{data}'
const DEFAULT_COIN = '2147483648'
/** The coin types other than Ethereum's that Send asks for, by the networks it sends on: the
 * default's, Arbitrum One's and OP Mainnet's, which Coinbase's gateway answers 400 for. */
const OTHER_COINS = [DEFAULT_COIN, String(0x80000000 + 42161), String(0x80000000 + 10)]
/** The names Send looks up on the play page (lib/ens.ts, ensAddress): dave.eth, with an address
 * for Ethereum and one for every network; bob.eth, Ethereum's only, a key's account; team.eth, the
 * team Safe's, a contract; carol.cb.id, kept offchain, Ethereum's only, its gateway refusing the
 * others as Coinbase's does; down.cb.id, whose gateway fails; empty.eth, no address; slow.eth,
 * whose lookup never answers; busy.eth, whose lookup the node refuses; old.eth, which expired in
 * November 2023, its records still Dave's (#260). */
const FORWARD: Record<string, EnsEntry> = {
  'dave.eth': { records: { '60': DAVE, [DEFAULT_COIN]: DAVE } },
  'bob.eth': { records: { '60': BOB } },
  'team.eth': { records: { '60': SAFE } },
  'carol.cb.id': { offchain: true, urls: [COINBASE_GATEWAY], records: { '60': CAROL }, gateway: Object.fromEntries(OTHER_COINS.map((c) => [c, 400])) },
  'down.cb.id': { offchain: true, urls: [COINBASE_GATEWAY], records: { '60': CAROL }, gateway: Object.fromEntries(['60', ...OTHER_COINS].map((c) => [c, 500])) },
  'empty.eth': {},
  'slow.eth': { slow: true },
  'busy.eth': { rpcFails: true },
  'old.eth': { records: { '60': DAVE, [DEFAULT_COIN]: DAVE }, expires: 1_700_000_000 },
}
/** ENS's forward lookups and the gateway, answered from FORWARD. */
export const ENS_NAMES = ensStandIn(FORWARD)
/** Sepolia's USDC (Circle's) and WETH; a USDT for the states priced as on mainnet; a token no price
 * list names. */
export const USDC: Address = '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238'
export const WETH = WETHS[CHAIN]
export const USDT = address('usdt')
export const FROST = address('frost')
/** Three tokens sent to the wallet unasked, as airdrops that pass for something else are (lib/hidden-
 * tokens.ts, spamSigns): one whose symbol sends people to a site, a USDT whose Т is Cyrillic, and
 * one with no decimals; no price list names them. */
export const SPAM = {
  visit: address('a token named after a site'),
  usdt: address('a usdt in another alphabet'),
  airdrop: address('an airdrop of no decimals'),
}
/** Who sent them. */
const AIRDROPPER = address('an airdropper')
/** A token of a huge supply, as SHIB is: no price list names it here. */
export const SHIB = address('shib')
/** Who a site's transaction pays. */
export const PAYEE: Address = '0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed'
/** An exchange's account, outside the sample data: it pays the wallet USDT (usdtFromOutside). */
export const EXCHANGE = address('an exchange')
/** The sample site: `site` connects it to the team Safe. */
export const SITE = 'https://app.example.org'
/** The contract the sample site's call went to, in the team Safe's history. */
export const SITE_CONTRACT = address('a site’s contract')
const ROOT = fixed('key tree root')

const ERC20 = parseAbi([
  'function balanceOf(address owner) view returns (uint256)',
  'function decimals() view returns (uint8)',
  'function symbol() view returns (string)',
  'function name() view returns (string)',
  'function totalSupply() view returns (uint256)',
  'function allowance(address owner, address spender) view returns (uint256)',
  'function transfer(address to, uint256 amount) returns (bool)',
  'function approve(address spender, uint256 amount) returns (bool)',
])

/** The transfers waiting in the team Safe's queue, at its next two nonces: 0.25 ETH to Bob, then
 * 500 USDC to Carol. */
export const WAITING: SafeTx = safeTx({ to: BOB, value: parseEther('0.25'), nonce: 3n })
export const WAITING_HASH = safeTxHashOf(CHAIN, SAFE, WAITING)
export const WAITING_USDC: SafeTx = safeTx({ to: USDC, value: 0n, data: encodeFunctionData({ abi: ERC20, functionName: 'transfer', args: [CAROL, parseUnits('500', 6)] }), nonce: 4n })
export const WAITING_USDC_HASH = safeTxHashOf(CHAIN, SAFE, WAITING_USDC)

/** Balances by address, in lower case, for `token`; a seed may change them before the app opens. */
const balances = (entries: [Address, bigint][] = []) => new Map(entries.map(([a, b]) => [a.toLowerCase(), b]))

/** An ERC-20 token's reads, with the balances `held` gives; a transfer or an approval answers true and changes nothing. */
function token(symbol: string, name: string, decimals: number, held: Map<string, bigint>): CallHandler {
  return (data) => {
    let d
    try {
      d = decodeFunctionData({ abi: ERC20, data })
    } catch {
      throw revert()
    }
    const result = (
      {
        balanceOf: () => held.get(String(d.args?.[0]).toLowerCase()) ?? 0n,
        decimals: () => decimals,
        symbol: () => symbol,
        name: () => name,
        totalSupply: () => 10n ** 15n,
        allowance: () => 0n,
        transfer: () => true,
        approve: () => true,
      } as Record<string, () => unknown>
    )[d.functionName]()
    return encodeFunctionResult({ abi: ERC20, functionName: d.functionName, result } as never)
  }
}

/** WETH's reads, as a token's (token); its withdraw, an unwrap, answers too and changes nothing. */
function weth(held: Map<string, bigint>): CallHandler {
  const erc20 = token('WETH', 'Wrapped Ether', 18, held)
  const withdraw = toFunctionSelector('function withdraw(uint256 wad)')
  return (data, from, chain) => (slice(data, 0, 4) === withdraw ? '0x' : erc20(data, from, chain))
}

const REVERSE = parseAbi(['function reverse(bytes lookupAddress, uint256 coinType) view returns (string primary, address resolver, address reverseResolver)'])

/** ENS's Universal Resolver: the primary names of Bob, Carol and Dave, any other address none; and
 * the names Send looks up (FORWARD). */
const ens: CallHandler = (data) => {
  let d
  try {
    d = decodeFunctionData({ abi: REVERSE, data })
  } catch {
    return ENS_NAMES.call(data)
  }
  const name = NAMES[String(d.args[0]).toLowerCase()]
  if (!name) throw revert()
  const resolver = getAddress(ENS_RESOLVER[CHAIN])
  return encodeFunctionResult({ abi: REVERSE, functionName: 'reverse', result: [name, resolver, resolver] })
}

const EXEC = parseAbi(['function execTransaction(address to, uint256 value, bytes data, uint8 operation, uint256 safeTxGas, uint256 baseGas, uint256 gasPrice, address gasToken, address refundReceiver, bytes signatures) payable returns (bool)'])
const MULTI_SEND = parseAbi(['function multiSend(bytes transactions) payable'])
const TRANSFER_EVENT = toEventSelector('Transfer(address,address,uint256)')

/** MultiSend's packed calls: operation, to, value, the data's length, the data. */
function multiSendCalls(data: Hex): { to: Address; value: bigint; data: Hex }[] {
  const packed = decodeFunctionData({ abi: MULTI_SEND, data }).args[0]
  const out: { to: Address; value: bigint; data: Hex }[] = []
  for (let at = 0; at < size(packed); ) {
    const to = getAddress(slice(packed, at + 1, at + 21))
    const value = hexToBigInt(slice(packed, at + 21, at + 53))
    const length = Number(hexToBigInt(slice(packed, at + 53, at + 85)))
    out.push({ to, value, data: length ? slice(packed, at + 85, at + 85 + length) : '0x' })
    at += 85 + length
  }
  return out
}

const transferLog = (address: string, from: Address, to: Address, amount: bigint) => ({
  address,
  topics: [TRANSFER_EVENT, padHex(from, { size: 32 }), padHex(to, { size: 32 })],
  data: padHex(`0x${amount.toString(16)}`, { size: 32 }),
})

/** eth_simulateV1 as Sepolia's public endpoint answers the app's run of a SafeTx (lib/balance-
 * changes.ts): execTransaction succeeds; each ETH transfer is logged at 0xEeee…EEeE, and a token's
 * transfer by the token. The Safe's call is one call, or MultiSendCallOnly's calls. */
function simulateV1(method: string, params: any[]): unknown {
  if (method !== 'eth_simulateV1') return undefined
  const call = params[0].blockStateCalls[0].calls[0] as { to: Address; data: Hex }
  const safe = getAddress(call.to)
  const [to, value, data, operation] = decodeFunctionData({ abi: EXEC, data: call.data }).args
  const calls = operation === 1 ? multiSendCalls(data) : [{ to, value, data }]
  const logs = calls.flatMap((c) => [
    ...(c.value > 0n ? [transferLog(ETH_LOG_SIMULATE, safe, c.to, c.value)] : []),
    ...(c.data.startsWith('0xa9059cbb') ? (([r, amount]) => [transferLog(c.to.toLowerCase(), safe, r, amount)])(decodeFunctionData({ abi: ERC20, data: c.data }).args as [Address, bigint]) : []),
  ])
  return [{ calls: [{ status: '0x1', returnData: padHex('0x1', { size: 32 }), gasUsed: '0x186a0', logs }] }]
}

/** The prices DefiLlama's API answers with on the play page, as on mainnet: ETH a little up on the
 * day and over the month, the stablecoins at about a dollar. */
const ETH_DAYS = [
  2961.4, 2987.2, 2950.8, 2918.3, 2944.6, 3002.1, 3038.7, 3011.5, 2976.2, 2995.8, 3049.3, 3087.6, 3064.1, 3021.9, 3040.5, 3092.8, 3121.4, 3098.2, 3072.6, 3110.3, 3156.9, 3139.5, 3101.7, 3128.4,
  3170.2, 3196.8, 3164.3, 3142.9, 3175.1, 3174.9,
]
/** ETH's last 24 hours, a point an hour: a dip in the night, up into the day, from about its price
 * a day ago (the last day's, 3174.9) to near now's. */
const ETH_HOURS = [
  3176.4, 3171.9, 3168.2, 3163.5, 3160.8, 3158.1, 3161.7, 3166.3, 3172.9, 3179.4, 3186.2, 3191.8, 3195.5, 3199.7, 3203.1, 3205.6, 3201.2, 3194.8, 3190.3, 3193.6, 3199.9, 3204.5, 3208.2,
  3211.4,
]
const near = (v: number, d: number, n = ETH_DAYS.length) => Array.from({ length: n }, (_, i) => Math.round((v + d * Math.sin(i * 1.7)) * 10_000) / 10_000)
export const MAINNET_PRICES: PriceData = {
  usd: { 'coingecko:ethereum': 3214.37, 'coingecko:tether': 1.0002, 'coingecko:usd-coin': 0.9999, 'coingecko:weth': 3213.91, 'coingecko:dai': 1.0001, 'coingecko:wrapped-bitcoin': 97_420.5 },
  pct: { 'coingecko:ethereum': 1.24, 'coingecko:tether': 0.02, 'coingecko:usd-coin': -0.01, 'coingecko:weth': 1.22, 'coingecko:dai': 0.01, 'coingecko:wrapped-bitcoin': -0.63 },
  days: {
    'coingecko:ethereum': ETH_DAYS,
    'coingecko:weth': ETH_DAYS.map((v) => Math.round((v - 0.5) * 10) / 10),
    'coingecko:tether': near(1.0001, 0.0003),
    'coingecko:usd-coin': near(0.9999, 0.0002),
    'coingecko:dai': near(1.0, 0.0004),
    'coingecko:wrapped-bitcoin': near(95_000, 1800),
  },
  hours: {
    'coingecko:ethereum': ETH_HOURS,
    'coingecko:weth': ETH_HOURS.map((v) => Math.round((v - 0.5) * 10) / 10),
    'coingecko:tether': near(1.0002, 0.0002, ETH_HOURS.length),
    'coingecko:usd-coin': near(0.9999, 0.0001, ETH_HOURS.length),
    'coingecko:dai': near(1.0001, 0.0002, ETH_HOURS.length),
    'coingecko:wrapped-bitcoin': near(97_000, 400, ETH_HOURS.length),
  },
}

/** The play page's chain priced as Ethereum is (lib/prices.ts, PRICED): its ETH, the USDT here, its
 * USDC and its WETH, the first three listed at 0 in a wallet that holds nothing. standIns undoes it. */
export function pricedAsMainnet() {
  // the logos of the tokens these stand in for, on Ethereum
  Object.assign(STAND_IN_LOGOS, {
    [`${CHAIN}-native`]: '1-native',
    [`${CHAIN}-${USDT.toLowerCase()}`]: '1-0xdac17f958d2ee523a2206206994597c13d831ec7',
    [`${CHAIN}-${USDC.toLowerCase()}`]: '1-0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48',
    [`${CHAIN}-${WETH.toLowerCase()}`]: '1-0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2',
  })
  PRICED[CHAIN] = [
    { token: null, symbol: 'ETH', decimals: 18, coin: 'coingecko:ethereum' },
    { token: USDT, symbol: 'USDT', decimals: 6, coin: 'coingecko:tether' },
    { token: USDC, symbol: 'USDC', decimals: 6, coin: 'coingecko:usd-coin' },
    { token: WETH, symbol: 'WETH', decimals: 18, coin: 'coingecko:weth' },
  ]
}

export type World = ReturnType<typeof standIns>

/** The chain, the relayer and Safe's service, as the sample data has them. */
export function standIns() {
  // a test network has no prices until a state prices it (pricedAsMainnet)
  delete PRICED[CHAIN]
  const core = standInCore()
  const chain = new ChainStandIn({ core })
  const relayer = new RelayerStandIn({ chain, currencies: { ETH: null, USDC } })
  const service = new QueueStandIn({ kind: 'service', base: chainById(CHAIN).service!, chain })
  chain.addSafe({ address: SAFE, owners: [OWNER, PROPOSER.address, THIRD_OWNER], threshold: 2, nonce: 3, balance: parseEther('1.42') })
  // its singleton in slot 0, as a Safe proxy keeps it: Safe v1.4.1's (L2)
  chain.setStorage(SAFE, 0n, SAFE_141.singletonL2)
  // nothing executed yet, so Safe's service holds no signature of its owners
  chain.addSafe({ address: ALL_SIGN_SAFE, owners: [OWNER, PROPOSER.address, THIRD_OWNER], threshold: 3, nonce: 0, balance: parseEther('0.6') })
  chain.setStorage(ALL_SIGN_SAFE, 0n, SAFE_141.singletonL2)
  for (const [address, owners, threshold] of [
    [NOT_LISTED.keys, [PROPOSER.address, THIRD_OWNER], 2],
    [NOT_LISTED.threeKeys, [PROPOSER.address, THIRD_OWNER, FOURTH_OWNER], 2],
    [NOT_LISTED.teammate, [TEAMMATE, THIRD_OWNER, FOURTH_OWNER], 2],
    [NOT_LISTED.teammateAllSign, [TEAMMATE, PROPOSER.address, THIRD_OWNER], 3],
    [NOT_LISTED.unofficial, [PROPOSER.address, THIRD_OWNER], 2],
  ] as const) {
    chain.addSafe({ address, owners: [...owners], threshold })
    if (address !== NOT_LISTED.unofficial) chain.setStorage(address, 0n, SAFE_141.singletonL2)
  }
  chain.addAdminOwner({ address: TEAMMATE, admin: TEAMMATE_ADMIN, counter: 1, slots: { 1: { verifier: VERIFIER_F, key: fixed('teammate’s browser key'), setting: 1 } } })
  chain.intercept((method, params) => (method === 'eth_getTransactionCount' && isAddressEqual(params[0], PROPOSER.address) ? toHex(PROPOSER_SENT) : undefined))
  chain.setBalance(WALLET, parseEther('0.3'))
  const held = {
    usdc: balances([[SAFE, parseUnits('2480', 6)], [WALLET, parseUnits('120', 6)]]),
    weth: balances([[SAFE, parseEther('0.75')], [WALLET, parseEther('0.05')]]),
    usdt: balances(),
    frost: balances(),
  }
  chain.setContract(USDC, token('USDC', 'USDC', 6, held.usdc))
  chain.setContract(WETH, weth(held.weth))
  chain.setContract(USDT, token('USDT', 'Tether USD', 6, held.usdt))
  chain.setContract(FROST, token('FROST', 'Frost', 18, held.frost))
  chain.setContract(ENS_RESOLVER[CHAIN], ens)
  chain.setContract(ETH_REGISTRAR, ENS_NAMES.registrar)
  chain.intercept(simulateV1)
  chain.addAdminOwner({
    address: OWNER,
    admin: FIRST_ADMIN,
    counter: 2,
    slots: { 1: { verifier: VERIFIER_F, key: KEY, setting: 1 }, 2: { verifier: VERIFIER_F, key: OTHER_KEY, setting: 2 } },
    trees: [{ safe: SAFE, slot: 1, root: ROOT, setting: 1, start: 0, height: 10 }],
  })
  const prices = new PriceStandIn(MAINNET_PRICES)
  // a build of mainnets' other two networks, for the states that stand one in (states.ts,
  // asMainnets): nothing held on them until a state puts it there (holdsOn)
  const op = l2(10)
  const arb = l2(42161)
  return { core, chain, relayer, service, prices, held, op, arb }
}

/** A stand-in of OP Mainnet (10) or Arbitrum One (42161), read straight through its own ctx
 * (lib/account-networks.ts, NETWORKS_STAND_IN): its USDC and WETH (lib/prices.ts, PRICED) as
 * contracts, their balances in `usdc` and `weth`; Safe's Transaction Service there (`service`), at
 * the network's own address, for Activity (#195), empty until a state lists something there. */
function l2(chainId: 10 | 42161) {
  const chain = new ChainStandIn({ chainId })
  const usdc = balances()
  const weth = balances()
  chain.setContract(L2_TOKENS[chainId].usdc, token('USDC', 'USD Coin', 6, usdc))
  chain.setContract(L2_TOKENS[chainId].weth, token('WETH', 'Wrapped Ether', 18, weth))
  const service = new QueueStandIn({ kind: 'service', base: chainById(chainId).service!, chain })
  return { chain, usdc, weth, service }
}

/** OP Mainnet's and Arbitrum One's USDC and WETH, the tokens they price (lib/prices.ts). */
export const L2_TOKENS: Record<10 | 42161, { usdc: Address; weth: Address }> = {
  10: { usdc: PRICED[10].find((t) => t.symbol === 'USDC')!.token!, weth: WETHS[10] },
  42161: { usdc: PRICED[42161].find((t) => t.symbol === 'USDC')!.token!, weth: WETHS[42161] },
}

/** What `who` holds on OP Mainnet's stand-in (`op`) or Arbitrum One's (`arb`): its ETH, USDC and
 * WETH; one not given keeps its balance. */
export function holdsOn(w: World, net: 'op' | 'arb', who: Address, h: { eth?: bigint; usdc?: bigint; weth?: bigint }) {
  if (h.eth !== undefined) w[net].chain.setBalance(who, h.eth)
  for (const k of ['usdc', 'weth'] as const) if (h[k] !== undefined) w[net][k].set(who.toLowerCase(), h[k]!)
}

/** fetch from now on: this page's own files as they are, the stand-ins, and nothing else. */
export function network(w: World) {
  const own = globalThis.fetch?.bind(globalThis)
  const here: Endpoint = {
    handles: (url) => typeof location !== 'undefined' && new URL(url, location.href).origin === location.origin,
    handle: (url, init) => own(url, init),
  }
  const refused: Endpoint = {
    handles: () => true,
    handle: async (url) => {
      console.warn(`play: refused ${url}`)
      throw new TypeError(`The play page reaches nothing on the network: ${url}`)
    },
  }
  stubNetwork(here, w.chain, w.relayer, w.service, w.op.service, w.arb.service, w.prices, ENS_NAMES.gateway, refused)
}

// --- seeds: what a state writes into this browser's storage ---

/** The password set, and unlocked. One PBKDF2 round instead of the app's 600,000. */
export const password = (db: IDBDatabase) => createVault(db, PASSWORD, 1)

/** The RPC and the relayer: the stand-ins. */
export async function settings(db: IDBDatabase, w: World) {
  await putSetting(db, `rpc:${CHAIN}`, w.chain.rpcUrl)
  await putSetting(db, 'relayer', w.relayer.url)
}

const word = (n: number | Hex) => padHex(typeof n === 'number' ? `0x${n.toString(16)}` : n, { size: 32 })
/** setSlot's call as the owner takes it (admin-chain.ts, opOfCall). */
const setSlotCall = (slot: number, key: Hex) => concat(['0x8acdb3b6', word(slot), word(0), word(0), word(VERIFIER_F), key, word(0)])

/** This browser paired: its key in slot 1 by operation 1, another browser's in slot 2 by operation
 * 2, both signed on the phone; its key tree for the team Safe, unless `tree` is false (the team
 * Safe not joined from this browser yet). */
export async function paired(db: IDBDatabase, tree = true) {
  const at = Date.now()
  const dev: AdminDeviceRecord = {
    id: 'this',
    kind: 'admin',
    keys: ADMIN_KEYS,
    owner: OWNER,
    firstAdmin: FIRST_ADMIN,
    adminDevice: 'phone',
    txDevice: 'browser',
    seed: fixed('device seed'),
    publicKey: KEY,
    keptLeaves: fixed('kept leaves'),
    slot: 1,
    setting: 1,
    createdAt: at,
  }
  await writeStrict(db, 'device', [dev])
  for (const [number, key] of [KEY, OTHER_KEY].entries())
    await putOp(db, { owner: OWNER, number: number + 1, op: { kind: 'set', slot: number + 1, was: null, key: { verifier: VERIFIER_F, key } }, request: '', signer: FIRST_ADMIN, call: setSlotCall(number + 1, key), at })
  if (!tree) return
  await putTree(db, { id: treeId(CHAIN, SAFE, ROOT), chain: CHAIN, safe: SAFE, owner: OWNER, device: 1, generation: 1, start: 0, height: 10, salt: fixed('tree salt'), root: ROOT, cache: '0x', createdAt: at, relayerFirst: true })
}

/** Both keys on the offline phone (a testnet companion): the same owner and slot, this browser
 * holding no key; `prepared`: the phone approved the Winterlock Wallet's first keys when it was
 * paired. */
export async function companion(db: IDBDatabase, prepared = true) {
  const at = Date.now()
  const dev: AdminDeviceRecord = {
    id: 'this',
    kind: 'admin',
    keys: ADMIN_KEYS,
    owner: OWNER,
    firstAdmin: FIRST_ADMIN,
    adminDevice: 'phone',
    txDevice: 'phone',
    publicKey: KEY,
    slot: 1,
    setting: 1,
    createdAt: at,
  }
  await writeStrict(db, 'device', [dev])
  await putOp(db, { owner: OWNER, number: 1, op: { kind: 'set', slot: 1, was: null, key: { verifier: VERIFIER_F, key: KEY } }, request: '', signer: FIRST_ADMIN, call: setSlotCall(1, KEY), at })
  if (!prepared) return
  const root = fixed('phone tree root')
  await putTree(db, { id: treeId(CHAIN, WALLET, root), chain: CHAIN, safe: WALLET, owner: OWNER, device: 1, generation: 1, start: 0, height: 10, root, phoneEnroll: fixed('phone enrollment'), createdAt: at, relayerFirst: true })
}

/** A companion setup under way from More options: both keys on the offline phone, its setup code
 * read for an owner with nothing set yet, so the pairing also prepares the wallet's payments. */
export const COMPANION_ADMIN: KeyRef = { verifier: VERIFIER_F, key: fixed('companion admin key') }
export const COMPANION_OWNER = ownerOf(COMPANION_ADMIN.verifier, COMPANION_ADMIN.key)
export const PHONE_KEY = fixed('the phone’s transaction key')

/** The team Safe and the Winterlock Wallet in the member's list; `first` shows at the start. */
export async function safes(db: IDBDatabase, first: Address = SAFE) {
  await addSafe(db, CHAIN, SAFE)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, first)
}

/** The two transfers proposed at the relayer, each with the proposer's signature: one of the two
 * each needs. */
export async function waiting(w: World) {
  for (const [tx, hash] of [[WAITING, WAITING_HASH], [WAITING_USDC, WAITING_USDC_HASH]] as const) {
    const a = await w.relayer.queue.propose(SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: await PROPOSER.sign({ hash }) })
    if (a.status >= 300) throw new Error(`the relayer’s stand-in refused the proposal: ${JSON.stringify(a.body)}`)
  }
}

/** The Safe check of `safe` with no answer: its read of the Safe's singleton (slot 0 of its storage),
 * which the join's own reads don't make, never answered (`stall`), so the check reads on, or
 * refused, so it fails. */
export function checkStalls(w: World, safe: Address, how: 'stall' | 'refuse') {
  const singleton = (p: any[]) => isAddressEqual(p[0], safe) && hexToBigInt(p[1]) === 0n
  if (how === 'refuse') w.chain.fail('eth_getStorageAt', 'the stand-in refuses this', singleton)
  else w.chain.intercept((method, p) => (method === 'eth_getStorageAt' && singleton(p) ? new Promise(() => {}) : undefined))
}

/** Bob and Carol in the address book. */
export async function book(db: IDBDatabase) {
  await putBookEntry(db, BOB, 'Bob')
  await putBookEntry(db, CAROL, 'Carol')
}

/** `origin` connected to the team Safe, or to `safe`. */
export const site = (db: IDBDatabase, origin = SITE, safe: Address = SAFE) => putSetting(db, 'dappSites', [{ origin, chain: CHAIN, safe, at: Date.now() }])

/** The team Safe's history at Safe's service, for Activity: your Winterlock signer added at nonce 0
 * twelve days ago, 200 USDC to Bob at nonce 1 four days ago, 1,500 FROST from Dave three days ago (a
 * token the service gives no details of, so its symbol and decimals come from the chain), a site's
 * call with 0.02 ETH that failed at nonce 2 yesterday, then 0.2 ETH from the member's Winterlock
 * Wallet and 0.5 ETH from Carol today. Each at a fixed time of its day (today's at 08:20 and 09:41,
 * or a minute ago before then, still in that order). */
export function history(w: World, now = Date.now()) {
  const at = dayAt(now)
  const done = executed(w, SAFE, 2)
  const when = (back: number, h: number, m: number) => new Date(at(back, h, m)).toISOString()
  w.service.token(USDC, 'USDC', 6)
  done(safeTx({ to: SAFE, data: ownerChangeData([], { kind: 'add', owner: OWNER, threshold: 2 }), nonce: 0n }), 'your signer added', at(12, 10, 2))
  done(safeTx({ to: USDC, data: encodeFunctionData({ abi: ERC20, functionName: 'transfer', args: [BOB, parseUnits('200', 6)] }), nonce: 1n }), '200 USDC to Bob', at(4, 11, 20))
  w.service.receive(SAFE, { from: DAVE, value: parseEther('1500'), token: FROST, hash: fixed('1,500 FROST from Dave'), at: when(3, 11, 2) })
  done(siteCall(2n, parseEther('0.02')), 'a site’s call', at(1, 16, 5), false)
  w.service.receive(SAFE, { from: WALLET, value: parseEther('0.2'), hash: fixed('0.2 ETH from the Winterlock Wallet'), at: when(0, 8, 20) })
  w.service.receive(SAFE, { from: CAROL, value: parseEther('0.5'), hash: fixed('0.5 ETH from Carol'), at: when(0, 9, 41) })
}

/** A call to the sample site's contract at `nonce`, paying `value`. */
const siteCall = (nonce: bigint, value: bigint) => safeTx({ to: SITE_CONTRACT, value, data: concat(['0x3593564c', word(0)]), nonce })

/** The time `back` days before `now` at h:m, or a minute ago if that is later: then a millisecond
 * on for each minute it was later (at most a day's 1,440), so two such times keep their order at any
 * hour and in any time zone. */
const dayAt = (now: number) => (back: number, h: number, m: number) => {
  const d = new Date(now)
  d.setDate(d.getDate() - back)
  d.setHours(h, m, 0, 0)
  const cap = now - 60_000
  return d.getTime() <= cap ? d.getTime() : cap + Math.floor((d.getTime() - cap) / 60_000)
}

/** A transaction of `safe` executed at `when`, as Safe's service lists it. */
const executed = (w: World, safe: Address, required: number) => (tx: SafeTx, label: string, when: number, ok = true) =>
  w.service.put(listing(safe, tx, safeTxHashOf(CHAIN, safe, tx), { isExecuted: true, isSuccessful: ok, transactionHash: fixed(label), executionDate: new Date(when).toISOString(), confirmationsRequired: required }))

/** What `who` holds: its ETH and its tokens; a token not given keeps its balance. */
export function holds(w: World, who: Address, h: { eth?: bigint; usdc?: bigint; weth?: bigint; usdt?: bigint; frost?: bigint }) {
  if (h.eth !== undefined) w.chain.setBalance(who, h.eth)
  for (const k of ['usdc', 'weth', 'usdt', 'frost'] as const) if (h[k] !== undefined) w.held[k].set(who.toLowerCase(), h[k]!)
}

/** The three tokens of SPAM sent to the Winterlock Wallet unasked three hours ago, as Safe's service
 * lists the transfers for Activity, and noted here as tokens the wallet dealt with (as a site's
 * request or a transaction in its queue notes one, lib/held-tokens.ts): 8,888 "Visit claim-
 * xyz.com", 18 decimals; 5,000 "USDТ", its Т Cyrillic, 6 decimals; 1,000 "AIRDROP", no decimals. The
 * chain answers for them from here on; Home lists them under "Other tokens" (lib/hidden-tokens.ts). */
export async function spamTokens(db: IDBDatabase, w: World, now = Date.now()) {
  for (const [t, symbol, decimals, amount] of [
    [SPAM.visit, 'Visit claim-xyz.com', 18, parseEther('8888')],
    [SPAM.usdt, 'USD\u0422', 6, parseUnits('5000', 6)],
    [SPAM.airdrop, 'AIRDROP', 0, 1000n],
  ] as const) {
    w.chain.setContract(t, token(symbol, symbol, decimals, balances([[WALLET, amount]])))
    w.service.receive(WALLET, { from: AIRDROPPER, value: amount, token: t, hash: fixed(`${symbol} airdropped`), at: new Date(now - 3 * 3_600_000).toISOString() })
  }
  await noteTokens(db, CHAIN, WALLET, [SPAM.visit, SPAM.usdt, SPAM.airdrop])
}

/** 1,234,567,890 SHIB paid into the Winterlock Wallet by EXCHANGE two hours ago, as Safe's service
 * lists it for Activity, and noted here as a token the wallet dealt with (lib/held-tokens.ts): an
 * amount whose whole part has ten digits (#199). The chain answers for it from here on. */
export async function shibIn(db: IDBDatabase, w: World, now = Date.now()) {
  const amount = parseEther('1234567890')
  w.chain.setContract(SHIB, token('SHIB', 'Shiba Inu', 18, balances([[WALLET, amount]])))
  w.service.token(SHIB, 'SHIB', 18)
  w.service.receive(WALLET, { from: EXCHANGE, value: amount, token: SHIB, hash: fixed('1,234,567,890 SHIB from an exchange'), at: new Date(now - 2 * 3_600_000).toISOString() })
  await noteTokens(db, CHAIN, WALLET, [SHIB])
}

/** Long amounts in the Winterlock Wallet's Activity (#199): the SHIB of shibIn, then 1,234.56 USDC
 * from Carol an hour ago, which its USDC holds (1,554.56 after the week's 320). */
export async function longAmounts(db: IDBDatabase, w: World, now = Date.now()) {
  await shibIn(db, w, now)
  w.service.receive(WALLET, { from: CAROL, value: parseUnits('1234.56', 6), token: USDC, hash: fixed('1,234.56 USDC from Carol'), at: new Date(now - 3_600_000).toISOString() })
  holds(w, WALLET, { usdc: parseUnits('1554.56', 6) })
}

/** The Winterlock Wallet created a week ago, its first transfer sent: on the chain at nonce 1, with
 * this browser's key tree for it, here and in the owner. */
export async function walletCreated(db: IDBDatabase, w: World) {
  const root = fixed('wallet tree root')
  w.chain.addSafe({ address: WALLET, owners: [OWNER], threshold: 1, nonce: 1 })
  w.chain.setStorage(WALLET, 0n, SAFE_141.singletonL2)
  w.chain.owner(OWNER).trees.push({ safe: WALLET, slot: 1, root, setting: 1, start: 0, height: 10 })
  await putTree(db, { id: treeId(CHAIN, WALLET, root), chain: CHAIN, safe: WALLET, owner: OWNER, device: 1, generation: 1, start: 0, height: 10, salt: fixed('wallet tree salt'), root, cache: '0x', createdAt: Date.now(), relayerFirst: true })
}

/** The Winterlock Wallet's week at Safe's service, for Activity: 0.3 ETH, 120 USDC and 0.05 WETH
 * from Carol seven days ago, 0.08 ETH to Bob at nonce 0 four days ago, 1,500 FROST three days ago,
 * 200 USDC from Bob two days ago and 0.2 ETH from Carol yesterday. Seen here, FROST is one of the
 * tokens Home reads (lib/held-tokens.ts). */
export async function walletHistory(db: IDBDatabase, w: World, now = Date.now()) {
  const at = dayAt(now)
  const when = (back: number, h: number, m: number) => new Date(at(back, h, m)).toISOString()
  w.service.token(USDC, 'USDC', 6)
  w.service.token(WETH, 'WETH', 18)
  w.service.token(FROST, 'FROST', 18)
  w.service.receive(WALLET, { from: CAROL, value: parseEther('0.3'), hash: fixed('0.3 ETH from Carol'), at: when(7, 10, 14) })
  w.service.receive(WALLET, { from: CAROL, value: parseUnits('120', 6), token: USDC, hash: fixed('120 USDC from Carol'), at: when(7, 10, 16) })
  w.service.receive(WALLET, { from: CAROL, value: parseEther('0.05'), token: WETH, hash: fixed('0.05 WETH from Carol'), at: when(7, 10, 19) })
  executed(w, WALLET, 1)(safeTx({ to: BOB, value: parseEther('0.08'), nonce: 0n }), '0.08 ETH to Bob', at(4, 18, 30))
  w.service.receive(WALLET, { from: SITE_CONTRACT, value: parseEther('1500'), token: FROST, hash: fixed('1,500 FROST'), at: when(3, 12, 5) })
  w.service.receive(WALLET, { from: BOB, value: parseUnits('200', 6), token: USDC, hash: fixed('200 USDC from Bob'), at: when(2, 9, 50) })
  w.service.receive(WALLET, { from: CAROL, value: parseEther('0.2'), hash: fixed('0.2 ETH from Carol'), at: when(1, 20, 12) })
  await noteTokens(db, CHAIN, WALLET, [FROST])
}

/** What came into the Winterlock Wallet on a build of mainnets' other two networks, as their
 * stand-ins of Safe's service list it, for Activity across networks (#195): on OP Mainnet 0.12 ETH
 * from Carol five days ago and 0.8 WETH from an exchange this morning; on Arbitrum One 0.25 ETH from
 * Carol yesterday and 1,000 USDC from an exchange this morning, so the three networks' days
 * interleave with the wallet's week on Ethereum (walletHistory). */
export function networksHistory(w: World, now = Date.now()) {
  const when = (back: number, h: number, m: number) => new Date(dayAt(now)(back, h, m)).toISOString()
  w.op.service.token(L2_TOKENS[10].weth, 'WETH', 18)
  w.arb.service.token(L2_TOKENS[42161].usdc, 'USDC', 6)
  w.op.service.receive(WALLET, { from: CAROL, value: parseEther('0.12'), hash: fixed('0.12 ETH from Carol on OP Mainnet'), at: when(5, 11, 2) })
  w.op.service.receive(WALLET, { from: EXCHANGE, value: parseEther('0.8'), token: L2_TOKENS[10].weth, hash: fixed('0.8 WETH from an exchange on OP Mainnet'), at: when(0, 8, 15) })
  w.arb.service.receive(WALLET, { from: CAROL, value: parseEther('0.25'), hash: fixed('0.25 ETH from Carol on Arbitrum One'), at: when(1, 14, 30) })
  w.arb.service.receive(WALLET, { from: EXCHANGE, value: parseUnits('1000', 6), token: L2_TOKENS[42161].usdc, hash: fixed('1,000 USDC from an exchange on Arbitrum One'), at: when(0, 10, 5) })
}

/** A swap through the sample site from the Winterlock Wallet two hours ago, at nonce 1: 0.05 ETH
 * paid, 160.12 USDC back, as Safe's service lists the transaction's transfers. The wallet's nonce is
 * 2 after it. */
export function walletSwap(w: World, now = Date.now()) {
  const swap = siteCall(1n, parseEther('0.05'))
  executed(w, WALLET, 1)(swap, 'a swap through the site', now - 2 * 3_600_000)
  w.service.moves(safeTxHashOf(CHAIN, WALLET, swap), { from: WALLET, to: SITE_CONTRACT, value: parseEther('0.05') }, { from: SITE_CONTRACT, to: WALLET, value: parseUnits('160.12', 6), token: USDC })
  w.chain.safe(WALLET).nonce = 2
}

/** 250 USDT paid into the Winterlock Wallet from outside an hour ago, by EXCHANGE: Safe's service
 * lists it for Activity, and this browser hasn't seen the wallet deal with USDT, so only the chain's
 * price list names it among the tokens Home and Send read (lib/held-tokens.ts, #143). */
export function usdtFromOutside(w: World, now = Date.now()) {
  w.service.token(USDT, 'USDT', 6)
  w.service.receive(WALLET, { from: EXCHANGE, value: parseUnits('250', 6), token: USDT, hash: fixed('250 USDT from an exchange'), at: new Date(now - 3_600_000).toISOString() })
  holds(w, WALLET, { usdt: parseUnits('250', 6) })
}

/** A call to the sample site's contract at the team Safe's nonce 5, paying 0.03 ETH, proposed and
 * signed by the member's own Winterlock signer (an approved hash, which the chain stand-in answers)
 * and listed at Safe's service: 1 of the 2 signatures it needs, so it waits on the other signers
 * (Activity's Waiting), after the two transfers that wait for the member's (`waiting`). */
export function waitingSigned(w: World) {
  const tx = siteCall(5n, parseEther('0.03'))
  const hash = safeTxHashOf(CHAIN, SAFE, tx)
  // an approved hash's signature: the owner in r, nothing in s, v 1
  const signature = concat([padHex(OWNER, { size: 32 }), padHex('0x0', { size: 32 }), '0x01'])
  w.service.put(listing(SAFE, tx, hash, { proposer: OWNER, confirmations: [{ owner: OWNER, signature, signatureType: 'APPROVED_HASH', submissionDate: new Date().toISOString() }] }))
  w.chain.safe(SAFE).approved.push(`${OWNER.toLowerCase()}:${hash.toLowerCase()}`)
}

/** More of the Winterlock Wallet's day at Safe's service, for Activity's looks, after its swap of
 * ETH for USDC (walletSwap, nonce 1): 41.86 USDC swapped for 0.0278 WETH through the sample site
 * half an hour ago at nonce 2, as the service lists the transaction's transfers; a call to the site
 * that moved nothing three hours ago at nonce 3; a call paying 0.01 ETH that failed four hours ago
 * at nonce 4. The wallet's nonce is 5 after them. */
export function walletCalls(w: World, now = Date.now()) {
  const done = executed(w, WALLET, 1)
  w.service.token(WETH, 'WETH', 18)
  const swap = siteCall(2n, 0n)
  done(swap, '41.86 USDC swapped for WETH', now - 30 * 60_000)
  w.service.moves(safeTxHashOf(CHAIN, WALLET, swap), { from: WALLET, to: SITE_CONTRACT, value: parseUnits('41.86', 6), token: USDC }, { from: SITE_CONTRACT, to: WALLET, value: parseEther('0.0278'), token: WETH })
  done(siteCall(3n, 0n), 'a call to the site', now - 3 * 3_600_000)
  done(siteCall(4n, parseEther('0.01')), 'a call to the site that failed', now - 4 * 3_600_000, false)
  w.chain.safe(WALLET).nonce = 5
}

/** Six tokens more on the chain for a Safe of many tokens (moreTokens), test tokens no price list
 * names: their symbols, names and what the Safe holds of each. */
const MORE_TOKENS = [
  ['DAI', 'Dai Stablecoin', parseEther('640')],
  ['LINK', 'ChainLink Token', parseEther('12.5')],
  ['UNI', 'Uniswap', parseEther('30')],
  ['AAVE', 'Aave Token', parseEther('1.2')],
  ['GNO', 'Gnosis', parseEther('0.5')],
  ['ARB', 'Arbitrum', parseEther('420')],
] as const

/** Tokens beside `who`'s ETH, USDC and WETH, each noted as one it dealt with (lib/held-tokens.ts),
 * so Home lists them: 250 USDT and 1,500 FROST, five rows; with `many` the six of MORE_TOKENS too,
 * eleven rows. */
export async function moreTokens(db: IDBDatabase, w: World, who: Address, many: boolean) {
  holds(w, who, { usdt: parseUnits('250', 6), frost: parseEther('1500') })
  const more = many
    ? MORE_TOKENS.map(([symbol, name, amount]) => {
        const at = address(`token ${symbol}`)
        w.chain.setContract(at, token(symbol, name, 18, balances([[who, amount]])))
        return at
      })
    : []
  await noteTokens(db, CHAIN, who, [USDT, FROST, ...more])
}

/** A transfer waiting on the all-sign Safe ("Treasury" where a state names it) at its nonce 0: 0.1
 * ETH to Carol, proposed at the relayer with the proposer's signature, one of the three it needs. */
export const TREASURY_WAITING: SafeTx = safeTx({ to: CAROL, value: parseEther('0.1'), nonce: 0n })
export const TREASURY_WAITING_HASH = safeTxHashOf(CHAIN, ALL_SIGN_SAFE, TREASURY_WAITING)

export async function treasuryWaiting(w: World) {
  const hash = TREASURY_WAITING_HASH
  const a = await w.relayer.queue.propose(ALL_SIGN_SAFE, { ...toService(TREASURY_WAITING), contractTransactionHash: hash, sender: PROPOSER.address, signature: await PROPOSER.sign({ hash }) })
  if (a.status >= 300) throw new Error(`the relayer’s stand-in refused the proposal: ${JSON.stringify(a.body)}`)
}

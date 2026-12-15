// Estimated balance changes (lib/balance-changes.ts): the moves read from a run's events and call
// frames, the large-outflow share (with the gas refund at its most where it is paid in an asset that
// leaves anyway), the run's call and storage override, and the order of methods
// against a stand-in RPC: eth_simulateV1, then debug_traceCall, then eth_call's check only, and the
// runs that don't happen (a used nonce, a Safe that keeps its slots elsewhere, the Safe refusing
// the stand-in signature).

import {
  type Address,
  type Hex,
  type PublicClient,
  createPublicClient,
  custom,
  decodeFunctionData,
  encodeFunctionData,
  encodeAbiParameters,
  encodeErrorResult,
  encodeFunctionResult,
  getAddress,
  multicall3Abi,
  pad,
  parseAbi,
  toEventSelector,
  toHex,
  zeroAddress,
} from 'viem'
import { describe, expect, it } from 'vitest'
import {
  ETH_LOG_EIP7708,
  ETH_LOG_SIMULATE,
  type Frame,
  LARGE_OUTFLOW_PERCENT,
  type Log,
  NONCE_SLOT,
  THRESHOLD_SLOT,
  WETH,
  approvalsIn,
  estimate,
  ethLogAddress,
  ethOfFrames,
  logsOfFrames,
  movesOf,
  netOutflows,
  outflowShare,
  refundOf,
  revertText,
  runCall,
  runOverride,
  runsAhead,
  simulate,
  transfersOf,
  tokensMoved,
  txKey,
  withoutEstimate,
} from '../src/lib/balance-changes'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { keptLabels } from '../src/lib/held-tokens'
import { PRICED } from '../src/lib/prices'
import { ERC20_ABI, SAFE_ABI, batchTx, safeTx } from '../src/lib/safe'
import { ChainStandIn, hostileToken, revert } from './chain-stand-in'
import { freshDb } from './helpers'

const SAFE = getAddress('0x68521c87Cb9B4F5F59316568a0A8b6B14fF46c0B')
const OWNER = getAddress('0x84B09d93781EB6400d705278be0eaD9b0B937BB3')
const OTHER_OWNER = getAddress('0x71Cbe81f65D5A2c5439aD55e6c053182cc3fdFCa')
const BOB = getAddress('0x00000000000000000000000000000000000000b0')
const TOKEN = getAddress('0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238')
const NFT = getAddress('0x00000000000000000000000000000000000007a1')
const MULTI = getAddress('0x0000000000000000000000000000000000001155')

const TRANSFER = toEventSelector('Transfer(address,address,uint256)')
const SINGLE = toEventSelector('TransferSingle(address,address,address,uint256,uint256)')
const BATCH = toEventSelector('TransferBatch(address,address,address,uint256[],uint256[])')
const FAILURE = toEventSelector('ExecutionFailure(bytes32,uint256)')
const topic = (a: string) => pad(a as Hex, { size: 32 })
const word = (v: bigint) => pad(toHex(v), { size: 32 })

const erc20 = (token: Address, from: Address, to: Address, amount: bigint): Log => ({ address: token, topics: [TRANSFER, topic(from), topic(to)], data: word(amount) })
const eth = (at: string, from: Address, to: Address, amount: bigint): Log => ({ address: at, topics: [TRANSFER, topic(from), topic(to)], data: word(amount) })
const erc721 = (token: Address, from: Address, to: Address, id: bigint): Log => ({ address: token, topics: [TRANSFER, topic(from), topic(to), word(id)], data: '0x' })
const single = (token: Address, from: Address, to: Address, id: bigint, value: bigint): Log => ({
  address: token,
  topics: [SINGLE, topic(OWNER), topic(from), topic(to)],
  data: encodeAbiParameters([{ type: 'uint256' }, { type: 'uint256' }], [id, value]),
})
const DEPOSIT = toEventSelector('Deposit(address,uint256)')
const WITHDRAWAL = toEventSelector('Withdrawal(address,uint256)')
// Sepolia's WETH: the stand-in RPC below is Sepolia's
const SEPOLIA_WETH = WETH[11155111]
const deposit = (weth: Address, dst: Address, wad: bigint): Log => ({ address: weth, topics: [DEPOSIT, topic(dst)], data: word(wad) })
const withdrawal = (weth: Address, src: Address, wad: bigint): Log => ({ address: weth, topics: [WITHDRAWAL, topic(src)], data: word(wad) })
const batch = (token: Address, from: Address, to: Address, ids: bigint[], values: bigint[]): Log => ({
  address: token,
  topics: [BATCH, topic(OWNER), topic(from), topic(to)],
  data: encodeAbiParameters([{ type: 'uint256[]' }, { type: 'uint256[]' }], [ids, values]),
})

describe('reading what moved', () => {
  it('reads ERC-20, ERC-721 and ERC-1155 transfers, and ETH only at the address given', () => {
    const logs = [
      erc20(TOKEN, SAFE, BOB, 5n),
      erc721(NFT, BOB, SAFE, 42n),
      single(MULTI, SAFE, BOB, 7n, 3n),
      batch(MULTI, BOB, SAFE, [1n, 2n], [10n, 20n]),
      eth(ETH_LOG_SIMULATE, SAFE, BOB, 100n),
      eth(ETH_LOG_EIP7708, SAFE, BOB, 100n),
    ]
    const t = transfersOf(logs, ETH_LOG_EIP7708)
    expect(t.map((x) => [x.asset.kind, x.amount])).toEqual([
      ['erc20', 5n],
      ['erc721', 1n],
      ['erc1155', 3n],
      ['erc1155', 10n],
      ['erc1155', 20n],
      ['eth', 100n],
    ])
    expect(t[1].asset).toEqual({ kind: 'erc721', token: NFT, id: 42n })
    expect(t[4].asset).toEqual({ kind: 'erc1155', token: MULTI, id: 2n })
    // no ETH logs counted without the address; the 0xEeee… ones when that is the one
    expect(transfersOf(logs, null).filter((x) => x.asset.kind === 'eth')).toHaveLength(0)
    expect(transfersOf([eth(ETH_LOG_SIMULATE, SAFE, BOB, 7n)], ETH_LOG_SIMULATE)).toEqual([{ asset: { kind: 'eth' }, from: SAFE.toLowerCase(), to: BOB.toLowerCase(), amount: 7n }])
  })

  it('skips events of those names in other layouts', () => {
    const logs: Log[] = [
      { address: TOKEN, topics: [TRANSFER, topic(SAFE), topic(BOB)], data: '0x01' },
      { address: TOKEN, topics: [TRANSFER], data: encodeAbiParameters([{ type: 'address' }, { type: 'address' }, { type: 'uint256' }], [SAFE, BOB, 1n]) },
      { address: MULTI, topics: [SINGLE, topic(OWNER), topic(SAFE), topic(BOB)], data: word(1n) },
      { address: MULTI, topics: [BATCH, topic(OWNER), topic(SAFE), topic(BOB)], data: encodeAbiParameters([{ type: 'uint256[]' }, { type: 'uint256[]' }], [[1n, 2n], [1n]]) },
      { address: MULTI, topics: [BATCH, topic(OWNER), topic(SAFE), topic(BOB)], data: '0x1234' },
      { address: 'not an address', topics: [TRANSFER, topic(SAFE), topic(BOB)], data: word(1n) },
    ]
    expect(transfersOf(logs, null)).toEqual([])
  })

  it('counts WETH’s Deposit and Withdrawal at the chain’s WETH only, and once where a Transfer says the same (#76)', () => {
    const weth = { kind: 'erc20', token: SEPOLIA_WETH }
    expect(transfersOf([deposit(SEPOLIA_WETH, SAFE, 10n), withdrawal(SEPOLIA_WETH, SAFE, 4n)], null, SEPOLIA_WETH)).toEqual([
      { asset: weth, from: zeroAddress, to: SAFE.toLowerCase(), amount: 10n },
      { asset: weth, from: SAFE.toLowerCase(), to: zeroAddress, amount: 4n },
    ])
    // another contract's events of those names, or no WETH known on the chain: not read
    expect(transfersOf([deposit(TOKEN, SAFE, 10n), withdrawal(TOKEN, SAFE, 4n)], null, SEPOLIA_WETH)).toEqual([])
    expect(transfersOf([deposit(SEPOLIA_WETH, SAFE, 10n)], null, null)).toEqual([])
    // a WETH that logs its mint as a Transfer from the zero address too: counted once
    expect(transfersOf([deposit(SEPOLIA_WETH, SAFE, 10n), erc20(SEPOLIA_WETH, zeroAddress, SAFE, 10n)], null, SEPOLIA_WETH)).toEqual([{ asset: weth, from: zeroAddress, to: SAFE.toLowerCase(), amount: 10n }])
    expect(movesOf(SAFE, transfersOf([deposit(SEPOLIA_WETH, SAFE, 10n), withdrawal(SEPOLIA_WETH, SAFE, 4n)], null, SEPOLIA_WETH))).toEqual([{ asset: weth, out: 4n, in: 10n }])
  })

  it('takes the chain’s own EIP-7708 logs for ETH when it has them, else eth_simulateV1’s', () => {
    expect(ethLogAddress([eth(ETH_LOG_SIMULATE, SAFE, BOB, 1n), eth(ETH_LOG_EIP7708, SAFE, BOB, 1n)])).toBe(ETH_LOG_EIP7708)
    expect(ethLogAddress([eth(ETH_LOG_SIMULATE, SAFE, BOB, 1n)])).toBe(ETH_LOG_SIMULATE)
    expect(ethLogAddress([erc20(TOKEN, SAFE, BOB, 1n)])).toBeNull()
  })

  it('sums out and in per asset, ETH first, and leaves out other accounts, the Safe to itself and nothing', () => {
    const t = transfersOf(
      [
        erc20(TOKEN, SAFE, BOB, 5n),
        erc20(TOKEN, BOB, SAFE, 2n),
        erc20(TOKEN, SAFE, BOB, 1n),
        erc20(TOKEN, BOB, OWNER, 99n),
        erc20(TOKEN, SAFE, SAFE, 50n),
        erc20(NFT, SAFE, BOB, 0n),
        eth(ETH_LOG_SIMULATE, SAFE, BOB, 9n),
      ],
      ETH_LOG_SIMULATE,
    )
    expect(movesOf(SAFE, t)).toEqual([
      { asset: { kind: 'eth' }, out: 9n, in: 0n },
      { asset: { kind: 'erc20', token: TOKEN }, out: 6n, in: 2n },
    ])
  })

  it('reads callTracer’s frames: logs and ETH of the frames that didn’t fail, no ETH for delegatecalls', () => {
    const top: Frame = {
      type: 'CALL',
      from: OWNER,
      to: SAFE,
      value: '0x0',
      logs: [erc20(TOKEN, SAFE, BOB, 1n)],
      calls: [
        { type: 'DELEGATECALL', from: SAFE, to: MULTI, value: '0x5' },
        { type: 'CALL', from: SAFE, to: BOB, value: '0x7', logs: [erc20(TOKEN, SAFE, BOB, 2n)] },
        { type: 'CALL', from: SAFE, to: BOB, value: '0x9', error: 'execution reverted', logs: [erc20(TOKEN, SAFE, BOB, 3n)], calls: [{ type: 'CALL', from: BOB, to: SAFE, value: '0x1' }] },
        { type: 'STATICCALL', from: SAFE, to: TOKEN },
        { type: 'CALLCODE', from: SAFE, to: BOB, value: '0x3' },
        { type: 'SELFDESTRUCT', from: BOB, to: SAFE, value: '0x4' },
        { type: 'CREATE2', from: SAFE, to: NFT, value: '0x6' },
      ],
    }
    expect(logsOfFrames(top).map((l) => BigInt(l.data))).toEqual([1n, 2n])
    expect(ethOfFrames(top).map((x) => [x.from, x.to, x.amount])).toEqual([
      [SAFE.toLowerCase(), BOB.toLowerCase(), 7n],
      [BOB.toLowerCase(), SAFE.toLowerCase(), 4n],
      [SAFE.toLowerCase(), NFT.toLowerCase(), 6n],
    ])
    expect(ethOfFrames({ ...top, error: 'execution reverted' })).toEqual([])
  })
})

describe('the large outflow', () => {
  it('is out less in per holding; an ERC-721 collection is one holding', () => {
    const net = netOutflows([
      { asset: { kind: 'eth' }, out: 10n, in: 4n },
      { asset: { kind: 'erc20', token: TOKEN }, out: 1n, in: 5n },
      { asset: { kind: 'erc721', token: NFT, id: 1n }, out: 1n, in: 0n },
      { asset: { kind: 'erc721', token: NFT, id: 2n }, out: 1n, in: 0n },
      { asset: { kind: 'erc1155', token: MULTI, id: 3n }, out: 2n, in: 0n },
    ])
    expect([...net].map(([k, v]) => [k, v.amount])).toEqual([
      ['eth', 6n],
      [`erc721:${NFT.toLowerCase()}`, 2n],
      [`erc1155:${MULTI.toLowerCase()}:3`, 2n],
    ])
  })

  it(`is large from ${LARGE_OUTFLOW_PERCENT}% of what the Safe held, all of it at most, and unknown without the balance`, () => {
    expect(LARGE_OUTFLOW_PERCENT).toBe(50n)
    expect(outflowShare(50n, 100n)).toEqual({ percent: 50, large: true })
    expect(outflowShare(49n, 100n)).toEqual({ percent: 49, large: false })
    expect(outflowShare(1n, 3n)).toEqual({ percent: 33, large: false })
    expect(outflowShare(2n, 3n)).toEqual({ percent: 66, large: true })
    expect(outflowShare(150n, 100n)).toEqual({ percent: 100, large: true })
    expect(outflowShare(1n, 0n)).toEqual({ percent: 100, large: true })
    expect(outflowShare(1n, null)).toBeNull()
  })
})

describe('the large outflow of a batch that wraps ETH, then pays with the WETH (#78, point 1)', () => {
  const ETH = 10n ** 18n
  // wrap 0.01 ETH (WETH's deposit: ETH out, WETH minted to the Safe), then send 0.005 WETH
  const logs = [eth(ETH_LOG_SIMULATE, SAFE, SEPOLIA_WETH, ETH / 100n), deposit(SEPOLIA_WETH, SAFE, ETH / 100n), erc20(SEPOLIA_WETH, SAFE, BOB, ETH / 200n)]

  it('lists the WETH coming in and going out, and counts no WETH outflow: on balance it comes in', () => {
    const moves = movesOf(SAFE, transfersOf(logs, ETH_LOG_SIMULATE, SEPOLIA_WETH))
    expect(moves).toEqual([
      { asset: { kind: 'eth' }, out: ETH / 100n, in: 0n },
      { asset: { kind: 'erc20', token: SEPOLIA_WETH }, out: ETH / 200n, in: ETH / 100n },
    ])
    expect([...netOutflows(moves).keys()]).toEqual(['eth'])
  })

  it('warns of no WETH, which the Safe didn’t hold before, at a stand-in RPC: only the ETH, 1% of what it holds', async () => {
    const s = stand(base({ eth: ETH, tokens: { [SEPOLIA_WETH.toLowerCase()]: { symbol: 'WETH', decimals: 18, balance: 0n } }, simulate: () => ok(logs) }))
    const e = await estimate(s.ctx, SAFE, safeTx({ to: getAddress('0x9641d764fc13c8B624c04430C7356C1C7C8102e2'), data: '0x8d80ff0a', operation: 1, nonce: 6n }))
    expect(e.outflows.map((o) => [o.key, o.amount, o.share])).toEqual([['eth', ETH / 100n, { percent: 1, large: false }]])
    expect(tokensMoved(e)).toEqual([SEPOLIA_WETH])
  })
})

describe('the large outflow, with the gas refund', () => {
  const USDC_TX = safeTx({ to: TOKEN, nonce: 0n, safeTxGas: 52_247n, baseGas: 5_000n, gasPrice: 10n, gasToken: TOKEN, refundReceiver: OTHER_OWNER })

  it('is the refund at its most, in ETH or in the gas token, and none without a gas price', () => {
    expect(refundOf(safeTx({ to: BOB, nonce: 0n, safeTxGas: 50_000n }))).toBeNull()
    expect(refundOf(safeTx({ to: BOB, nonce: 0n, safeTxGas: 50_000n, baseGas: 1_000n, gasPrice: 3n }))).toEqual({ asset: { kind: 'eth' }, amount: 153_000n })
    expect(refundOf(USDC_TX)).toEqual({ asset: { kind: 'erc20', token: TOKEN }, amount: 572_470n })
  })

  it('counts a refund in the token that goes out: 1 USDC plus up to 0.57247 USDC of 2 USDC is up to 79%', () => {
    const net = netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 1_000_000n, in: 0n }], refundOf(USDC_TX))
    expect([...net].map(([k, v]) => [k, v.amount, v.refund])).toEqual([[`erc20:${TOKEN.toLowerCase()}`, 1_572_470n, 572_470n]])
    // rounded up, as it is a most; without the refund it was half
    expect(outflowShare(1_572_470n, 2_000_000n, true)).toEqual({ percent: 79, large: true })
    expect(outflowShare(1_000_000n, 2_000_000n)).toEqual({ percent: 50, large: true })
    // a refund that makes a small outflow large
    const small = netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 400_000n, in: 0n }], refundOf(USDC_TX))
    expect(outflowShare(small.get(`erc20:${TOKEN.toLowerCase()}`)!.amount, 2_000_000n, true)).toEqual({ percent: 49, large: false })
    expect(outflowShare(small.get(`erc20:${TOKEN.toLowerCase()}`)!.amount, 1_500_000n, true)).toEqual({ percent: 65, large: true })
  })

  it('leaves another token’s outflow as it is, and gives the refund an entry of its own', () => {
    const net = netOutflows([{ asset: { kind: 'erc1155', token: MULTI, id: 3n }, out: 2n, in: 0n }, { asset: { kind: 'eth' }, out: 5n, in: 0n }], refundOf(USDC_TX))
    expect([...net].map(([k, v]) => [k, v.amount, v.refund, v.feeOnly])).toEqual([
      [`erc1155:${MULTI.toLowerCase()}:3`, 2n, undefined, undefined],
      ['eth', 5n, undefined, undefined],
      [`erc20:${TOKEN.toLowerCase()}`, 572_470n, 572_470n, true],
    ])
  })

  it('takes what comes in of the refund’s token off the refund: the difference under it, no entry from it up', () => {
    // 0.1 USDC comes in, the refund is up to 0.57247 USDC: up to 0.47247 USDC leaves, the fee's
    expect([...netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 0n, in: 100_000n }], refundOf(USDC_TX))]).toEqual([
      [`erc20:${TOKEN.toLowerCase()}`, { asset: { kind: 'erc20', token: TOKEN }, amount: 472_470n, refund: 572_470n, feeOnly: true }],
    ])
    // 100 USDC comes in: the wallet ends with more, no entry
    expect(netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 0n, in: 100_000_000n }], refundOf(USDC_TX)).size).toBe(0)
    // exactly the refund comes in: nothing leaves on balance
    expect(netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 0n, in: 572_470n }], refundOf(USDC_TX)).size).toBe(0)
    // some goes out, more comes in, less than the refund: still the fee's, as nothing else leaves
    expect(netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 100_000n, in: 300_000n }], refundOf(USDC_TX)).get(`erc20:${TOKEN.toLowerCase()}`)).toEqual({
      asset: { kind: 'erc20', token: TOKEN },
      amount: 372_470n,
      refund: 572_470n,
      feeOnly: true,
    })
    // what leaves anyway, less some that comes in, plus the refund: not the fee's alone
    expect(netOutflows([{ asset: { kind: 'erc20', token: TOKEN }, out: 300_000n, in: 100_000n }], refundOf(USDC_TX)).get(`erc20:${TOKEN.toLowerCase()}`)).toEqual({
      asset: { kind: 'erc20', token: TOKEN },
      amount: 772_470n,
      refund: 572_470n,
    })
  })

  it('checks a fee alone: ETH goes out, a fee of up to 1.9 USDC of 2 USDC is up to 95%', () => {
    // 1.9 USDC at its most: (safeTxGas + baseGas) · gasPrice
    const tx = safeTx({ to: BOB, value: 10n ** 16n, nonce: 0n, safeTxGas: 180_000n, baseGas: 10_000n, gasPrice: 10n, gasToken: TOKEN, refundReceiver: OTHER_OWNER })
    const net = netOutflows([{ asset: { kind: 'eth' }, out: 10n ** 16n, in: 0n }], refundOf(tx))
    expect(net.get('eth')).toEqual({ asset: { kind: 'eth' }, amount: 10n ** 16n })
    const fee = net.get(`erc20:${TOKEN.toLowerCase()}`)!
    expect(fee).toEqual({ asset: { kind: 'erc20', token: TOKEN }, amount: 1_900_000n, refund: 1_900_000n, feeOnly: true })
    expect(outflowShare(fee.amount, 2_000_000n, true)).toEqual({ percent: 95, large: true })
    // a small fee alone is no warning
    expect(outflowShare(fee.amount, 20_000_000n, true)).toEqual({ percent: 10, large: false })
    // no gas price: no refund, no entry
    expect(netOutflows([{ asset: { kind: 'eth' }, out: 5n, in: 0n }], refundOf(safeTx({ to: BOB, value: 5n, nonce: 0n, safeTxGas: 50_000n }))).size).toBe(1)
  })

  it('counts a refund in ETH in the ETH that goes out', () => {
    const tx = safeTx({ to: BOB, value: 600n, nonce: 0n, safeTxGas: 20n, baseGas: 5n, gasPrice: 2n })
    const net = netOutflows([{ asset: { kind: 'eth' }, out: 600n, in: 0n }], refundOf(tx))
    expect(net.get('eth')).toEqual({ asset: { kind: 'eth' }, amount: 650n, refund: 50n })
    expect(outflowShare(650n, 1_000n, true)).toEqual({ percent: 65, large: true })
  })

  it('rounds a most up, never past 100', () => {
    expect(outflowShare(1n, 3n, true)).toEqual({ percent: 34, large: false })
    expect(outflowShare(50n, 100n, true)).toEqual({ percent: 50, large: true })
    expect(outflowShare(999n, 1_000n, true)).toEqual({ percent: 100, large: true })
    expect(outflowShare(1_001n, 1_000n, true)).toEqual({ percent: 100, large: true })
  })
})

describe('the run’s call', () => {
  it('is execTransaction without the refund, from the signer, with its approved-hash signature', () => {
    const tx = safeTx({ to: BOB, value: 5n, data: '0xabcd', nonce: 9n, safeTxGas: 70_000n, baseGas: 1n, gasPrice: 2n, gasToken: TOKEN, refundReceiver: OTHER_OWNER })
    const c = runCall(SAFE, tx, OWNER)
    expect(c.from).toBe(OWNER)
    expect(c.to).toBe(SAFE)
    const d = decodeFunctionData({ abi: SAFE_ABI, data: c.data })
    expect(d.functionName).toBe('execTransaction')
    expect(d.args).toEqual([BOB, 5n, '0xabcd', 0, 70_000n, 0n, 0n, zeroAddress, zeroAddress, `${topic(OWNER)}${'0'.repeat(64)}01`.toLowerCase()])
  })

  it('overrides the threshold to 1 and the nonce to the SafeTx’s', () => {
    expect(runOverride(12n)).toEqual({ [word(THRESHOLD_SLOT)]: word(1n), [word(NONCE_SLOT)]: word(12n) })
    expect(THRESHOLD_SLOT).toBe(4n)
    expect(NONCE_SLOT).toBe(5n)
  })

  it('reads Error(string) from revert data only', () => {
    expect(revertText(encodeErrorResult({ abi: parseAbi(['error Error(string)']), errorName: 'Error', args: ['GS013'] }))).toBe('GS013')
    expect(revertText('0x12345678')).toBeUndefined()
    expect(revertText(undefined)).toBeUndefined()
  })

  it('has one key per quote', () => {
    const t = safeTx({ to: BOB, value: 1n, nonce: 3n })
    expect(txKey(1, SAFE, t)).toBe(txKey(1, SAFE, { ...t }))
    expect(txKey(1, SAFE, t)).not.toBe(txKey(1, SAFE, { ...t, gasPrice: 1n }))
    expect(txKey(1, SAFE, t)).not.toBe(txKey(1, SAFE, { ...t, nonce: 4n }))
  })
})

// --- a stand-in RPC ---

const SAFE_READS = parseAbi([
  'function nonce() view returns (uint256)',
  'function getThreshold() view returns (uint256)',
  'function getOwners() view returns (address[])',
  'function VERSION() view returns (string)',
])
const BALANCE_1155 = parseAbi(['function balanceOf(address owner, uint256 id) view returns (uint256)'])

const rpcError = (code: number, message: string, data?: Hex) => Object.assign(new Error(message), { code, data })
const methodMissing = (m: string) => rpcError(-32601, `the method ${m} does not exist/is not available`)
const reverts = (reason: string) => encodeErrorResult({ abi: parseAbi(['error Error(string)']), errorName: 'Error', args: [reason] })

interface Chain {
  nonce: bigint
  threshold: bigint
  owners: Address[]
  slots?: { threshold?: bigint; nonce?: bigint }
  eth: bigint
  tokens: Record<string, { symbol?: string; decimals?: number; balance?: bigint; supply?: bigint }>
  simulate?: (params: any) => any
  trace?: (params: any) => any
  call?: (params: any) => any
}

/** A stand-in RPC for one Safe: its reads, its tokens, and the three methods as `c` answers them. */
function stand(c: Chain): { ctx: Ctx; asked: { method: string; params: any }[] } {
  const asked: { method: string; params: any }[] = []
  const request = async ({ method, params }: { method: string; params?: any }) => {
    asked.push({ method, params })
    switch (method) {
      case 'eth_chainId':
        return toHex(11155111)
      case 'eth_getCode':
        return '0x6080'
      case 'eth_getBalance':
        return toHex(c.eth)
      case 'eth_getStorageAt': {
        const slot = BigInt(params[1])
        if (slot === THRESHOLD_SLOT) return word(c.slots?.threshold ?? c.threshold)
        if (slot === NONCE_SLOT) return word(c.slots?.nonce ?? c.nonce)
        return word(0n)
      }
      case 'eth_simulateV1':
        if (!c.simulate) throw methodMissing(method)
        return c.simulate(params)
      case 'debug_traceCall':
        if (!c.trace) throw methodMissing(method)
        return c.trace(params)
      case 'eth_call': {
        const { to, data } = params[0] as { to: Address; data: Hex }
        if (to.toLowerCase() === SAFE.toLowerCase()) {
          if (data.startsWith('0x6a761202')) {
            if (!c.call) throw rpcError(-32602, 'invalid argument 2: state override not supported')
            return c.call(params)
          }
          const d = decodeFunctionData({ abi: SAFE_READS, data })
          const v = { nonce: c.nonce, getThreshold: c.threshold, getOwners: c.owners, VERSION: '1.4.1' }[d.functionName]
          return encodeFunctionResult({ abi: SAFE_READS, functionName: d.functionName, result: v as never })
        }
        const t = c.tokens[to.toLowerCase()]
        if (!t) throw rpcError(3, 'execution reverted', '0x')
        // totalSupply(), where the token answers one (#89)
        if (data === '0x18160ddd') {
          if (t.supply === undefined) throw rpcError(3, 'execution reverted', '0x')
          return word(t.supply)
        }
        if (data.startsWith('0x00fdd58e')) {
          if (t.balance === undefined) throw rpcError(3, 'execution reverted', '0x')
          return encodeFunctionResult({ abi: BALANCE_1155, functionName: 'balanceOf', result: t.balance })
        }
        const d = decodeFunctionData({ abi: ERC20_ABI, data })
        const v = { symbol: t.symbol, decimals: t.decimals, balanceOf: t.balance }[d.functionName as 'symbol']
        if (v === undefined) throw rpcError(3, 'execution reverted', '0x')
        return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName as 'symbol', result: v as never })
      }
    }
    throw methodMissing(method)
  }
  const client = createPublicClient({ transport: custom({ request }, { retryCount: 0 }) }) as PublicClient
  return { ctx: { chain: chainById(11155111), rpcUrl: 'https://rpc.example/key-in-path', client }, asked }
}

const base = (over: Partial<Chain> = {}): Chain => ({
  nonce: 6n,
  threshold: 2n,
  owners: [OWNER, OTHER_OWNER],
  eth: 1_000n,
  tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 10_000n } },
  ...over,
})
const TX = safeTx({ to: TOKEN, data: '0xa9059cbb', nonce: 6n, safeTxGas: 50_000n, gasPrice: 3n, refundReceiver: OTHER_OWNER })
const ok = (logs: Log[], returnData: Hex = word(1n)) => [{ calls: [{ status: '0x1', returnData, logs }] }]

describe('the allowances a transaction sets (#80)', () => {
  const APPROVE = parseAbi(['function approve(address spender, uint256 amount) returns (bool)'])
  const approve = (amount: bigint) => encodeFunctionData({ abi: APPROVE, functionName: 'approve', args: [BOB, amount] })
  it('are read from its own calls: the call itself, or each call of a batch', () => {
    const max = 2n ** 256n - 1n
    expect(approvalsIn(safeTx({ to: TOKEN, data: approve(max), nonce: 0n }))).toEqual([{ kind: 'erc20', how: 'approve', token: TOKEN, spender: BOB, amount: max }])
    expect(
      approvalsIn(
        batchTx(
          [
            { to: TOKEN, value: 0n, data: approve(5n) },
            { to: BOB, value: 1n, data: '0x' },
          ],
          0n,
        ),
      ),
    ).toEqual([{ kind: 'erc20', how: 'approve', token: TOKEN, spender: BOB, amount: 5n }])
    // a transfer sets none; a delegatecall's isn't the Safe's own call to the token
    expect(approvalsIn(safeTx({ to: TOKEN, data: encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [BOB, 5n] }), nonce: 0n }))).toEqual([])
    expect(approvalsIn(safeTx({ to: TOKEN, data: approve(5n), operation: 1, nonce: 0n }))).toEqual([])
  })

  it('reads the total supply of each and what the Safe holds of it now, where the token answers (#89)', async () => {
    const tx = safeTx({ to: TOKEN, data: approve(10n ** 40n), nonce: 6n })
    const s = stand(base({ tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 10_000n, supply: 10n ** 15n } }, simulate: () => ok([]) }))
    const e = await estimate(s.ctx, SAFE, tx)
    expect(e.tokens).toEqual({ [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6, supply: 10n ** 15n } })
    expect(e.held).toEqual({ [TOKEN.toLowerCase()]: 10_000n })
    // a token that answers neither: nothing, and the exact test alone decides
    const none = stand(base({ tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6 } }, simulate: () => ok([]) }))
    const n = await estimate(none.ctx, SAFE, tx)
    expect(n.tokens).toEqual({ [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6 } })
    expect(n.held).toEqual({})
    // where the RPC can't run it, the box lists the allowance all the same, with the same reads
    const checked = stand(base({ tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 1n, supply: 5n } }, call: () => word(1n) }))
    const c = await estimate(checked.ctx, SAFE, tx)
    expect(c.simulation.kind).toBe('checked')
    expect(c.tokens[TOKEN.toLowerCase()].supply).toBe(5n)
    expect(c.held).toEqual({ [TOKEN.toLowerCase()]: 1n })
  })
})

describe('where the estimate stands', () => {
  it('signs without an estimate only where the RPC ran nothing: not while it runs, not where the call fails', () => {
    expect(['running', 'ran', 'fails', 'used'].map((x) => withoutEstimate(x as any))).toEqual([false, false, false, false])
    expect(['error', 'not-run', 'checked'].map((x) => withoutEstimate(x as any))).toEqual([true, true, true])
  })
})

describe('simulate, against a stand-in RPC', () => {
  it('runs eth_simulateV1 first, with the override, from the first signer, and reads the moves', async () => {
    const s = stand(
      base({
        simulate: () => ok([erc20(TOKEN, SAFE, BOB, 6_000n), eth(ETH_LOG_EIP7708, SAFE, BOB, 300n), eth(ETH_LOG_SIMULATE, SAFE, BOB, 300n), erc20(TOKEN, BOB, OWNER, 1n)]),
      }),
    )
    const e = await estimate(s.ctx, SAFE, TX)
    expect(e.simulation).toEqual({
      kind: 'ran',
      method: 'eth_simulateV1',
      success: true,
      moves: [
        { asset: { kind: 'eth' }, out: 300n, in: 0n },
        { asset: { kind: 'erc20', token: TOKEN }, out: 6_000n, in: 0n },
      ],
    })
    expect(e.host).toBe('rpc.example')
    expect(e.tokens).toEqual({ [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6 } })
    // TX's refund is paid in ETH, at most 50,000 gas at 3 wei: the ETH that goes out counts it
    expect(e.outflows.map((o) => [o.key, o.amount, o.refund, o.share])).toEqual([
      ['eth', 150_300n, 150_000n, { percent: 100, large: true }],
      [`erc20:${TOKEN.toLowerCase()}`, 6_000n, undefined, { percent: 60, large: true }],
    ])
    const sim = s.asked.find((a) => a.method === 'eth_simulateV1')!.params
    expect(sim[1]).toBe('latest')
    expect(sim[0].traceTransfers).toBe(true)
    expect(sim[0].validation).toBe(false)
    const block = sim[0].blockStateCalls[0]
    expect(block.stateOverrides).toEqual({ [SAFE]: { stateDiff: runOverride(6n) } })
    expect(block.calls).toEqual([runCall(SAFE, TX, OWNER)])
    expect(s.asked.some((a) => a.method === 'debug_traceCall')).toBe(false)
  })

  it('says the Safe’s call fails: a revert (GS013 is that), a false return, or ExecutionFailure', async () => {
    const gs013 = stand(base({ simulate: () => [{ calls: [{ status: '0x0', returnData: reverts('GS013'), logs: [], error: { message: 'execution reverted', data: reverts('GS013') } }] }] }))
    expect((await simulate(gs013.ctx, SAFE, TX))).toEqual({ kind: 'ran', method: 'eth_simulateV1', success: false, moves: [] })
    const guard = stand(base({ simulate: () => [{ calls: [{ status: '0x0', returnData: reverts('not on the list'), logs: [] }] }] }))
    expect(await simulate(guard.ctx, SAFE, TX)).toEqual({ kind: 'ran', method: 'eth_simulateV1', success: false, reason: 'not on the list', moves: [] })
    const falsy = stand(base({ simulate: () => ok([erc20(TOKEN, SAFE, BOB, 1n)], word(0n)) }))
    expect(await simulate(falsy.ctx, SAFE, TX)).toEqual({ kind: 'ran', method: 'eth_simulateV1', success: false, moves: [] })
    const failure = stand(base({ simulate: () => ok([{ address: SAFE, topics: [FAILURE], data: '0x' }]) }))
    expect((await simulate(failure.ctx, SAFE, TX)) as any).toMatchObject({ kind: 'ran', success: false })
    // nothing is listed and no share is read for a call that fails
    const e = await estimate(falsy.ctx, SAFE, TX)
    expect(e.outflows).toEqual([])
    expect(falsy.asked.some((a) => a.method === 'eth_getBalance')).toBe(false)
  })

  it('doesn’t count a run the Safe refused for its stand-in signature as the call failing', async () => {
    const s = stand(base({ simulate: () => [{ calls: [{ status: '0x0', returnData: reverts('GS026'), logs: [] }] }] }))
    expect(await simulate(s.ctx, SAFE, TX)).toEqual({ kind: 'not-run', reason: 'the Safe refused the run’s stand-in signature (GS026)' })
  })

  it('goes on to debug_traceCall without eth_simulateV1, and reads ETH from the frames', async () => {
    const top: Frame = {
      type: 'CALL',
      from: OWNER,
      to: SAFE,
      output: word(1n),
      calls: [{ type: 'CALL', from: SAFE, to: TOKEN, value: '0x0', logs: [erc20(TOKEN, SAFE, BOB, 7n)] }, { type: 'CALL', from: SAFE, to: BOB, value: toHex(500n) }],
    }
    const s = stand(base({ trace: () => top }))
    const r = await simulate(s.ctx, SAFE, TX)
    expect(r).toEqual({
      kind: 'ran',
      method: 'debug_traceCall',
      success: true,
      moves: [
        { asset: { kind: 'eth' }, out: 500n, in: 0n },
        { asset: { kind: 'erc20', token: TOKEN }, out: 7n, in: 0n },
      ],
    })
    const p = s.asked.find((a) => a.method === 'debug_traceCall')!.params
    expect(p[0]).toEqual(runCall(SAFE, TX, OWNER))
    expect(p[2]).toEqual({ tracer: 'callTracer', tracerConfig: { withLog: true }, stateOverrides: { [SAFE]: { stateDiff: runOverride(6n) } } })
    // a chain with EIP-7708 logs ETH itself: the frames' values aren't counted again
    const seven = stand(base({ trace: () => ({ ...top, logs: [eth(ETH_LOG_EIP7708, SAFE, BOB, 500n)] }) }))
    expect(((await simulate(seven.ctx, SAFE, TX)) as any).moves[0]).toEqual({ asset: { kind: 'eth' }, out: 500n, in: 0n })
    // the top frame failing is the call failing
    const failed = stand(base({ trace: () => ({ ...top, error: 'execution reverted', revertReason: 'GS013' }) }))
    expect(await simulate(failed.ctx, SAFE, TX)).toEqual({ kind: 'ran', method: 'debug_traceCall', success: false, moves: [] })
  })

  it('without either, only checks with eth_call whether the call fails, and says what each answered', async () => {
    const fine = stand(base({ call: () => word(1n) }))
    const r = await simulate(fine.ctx, SAFE, TX)
    expect(r).toMatchObject({ kind: 'checked', success: true })
    expect((r as any).tried).toHaveLength(2)
    expect((r as any).tried[0]).toMatch(/^eth_simulateV1: /)
    const call = fine.asked.find((a) => a.method === 'eth_call' && a.params[0].data.startsWith('0x6a761202'))!.params
    expect(call[0].from.toLowerCase()).toBe(OWNER.toLowerCase())
    expect(call[2]).toEqual({ [SAFE]: { stateDiff: runOverride(6n) } })
    const falsy = stand(base({ call: () => word(0n) }))
    expect(await simulate(falsy.ctx, SAFE, TX)).toMatchObject({ kind: 'checked', success: false })
    const reverted = stand(
      base({
        call: () => {
          throw rpcError(3, 'execution reverted: GS013', reverts('GS013'))
        },
      }),
    )
    expect(await simulate(reverted.ctx, SAFE, TX)).toMatchObject({ kind: 'checked', success: false, reason: undefined })
    const refused = stand(
      base({
        call: () => {
          throw rpcError(3, 'execution reverted: GS025', reverts('GS025'))
        },
      }),
    )
    expect(await simulate(refused.ctx, SAFE, TX)).toMatchObject({ kind: 'not-run', reason: 'the Safe refused the run’s stand-in signature (GS025)' })
    // no state override either: nothing ran
    const none = stand(base())
    const n = await simulate(none.ctx, SAFE, TX)
    // the endpoint's: another endpoint would run it (Settings, Networks)
    expect(n).toMatchObject({ kind: 'not-run', reason: 'the RPC answers none of eth_simulateV1, debug_traceCall and eth_call with a state override', endpoint: true })
    expect((await simulate(refused.ctx, SAFE, TX) as any).endpoint).toBeUndefined()
    expect((n as any).tried).toHaveLength(3)
    // the RPC's URL path, which may hold a key, isn't in what it says
    expect(JSON.stringify(n)).not.toContain('key-in-path')
  })

  it('doesn’t run a used nonce, a Safe with its slots elsewhere, or a Safe without signers', async () => {
    const used = stand(base({ simulate: () => ok([]) }))
    expect(await simulate(used.ctx, SAFE, { ...TX, nonce: 3n })).toEqual({ kind: 'used', nonce: 3n })
    expect(used.asked.some((a) => a.method === 'eth_simulateV1')).toBe(false)
    // queued behind others: run all the same, and said so
    const ahead = stand(base({ simulate: () => ok([]) }))
    expect(await simulate(ahead.ctx, SAFE, { ...TX, nonce: 8n })).toMatchObject({ kind: 'ran', behind: true })
    expect((await simulate(ahead.ctx, SAFE, TX)).behind).toBeUndefined()
    const moved = stand(base({ simulate: () => ok([]), slots: { threshold: 0n } }))
    expect(await simulate(moved.ctx, SAFE, TX)).toEqual({ kind: 'not-run', reason: 'this Safe doesn’t keep its threshold and nonce where Safe’s contracts do' })
    expect(moved.asked.some((a) => a.method === 'eth_simulateV1')).toBe(false)
    const nonceElsewhere = stand(base({ simulate: () => ok([]), slots: { nonce: 0n } }))
    expect((await simulate(nonceElsewhere.ctx, SAFE, TX)).kind).toBe('not-run')
    const empty = stand(base({ simulate: () => ok([]), owners: [] }))
    expect((await simulate(empty.ctx, SAFE, TX)).kind).toBe('not-run')
  })

  it('runs a batch as it is: the delegatecall to MultiSendCallOnly in the call', async () => {
    const s = stand(base({ simulate: () => ok([]) }))
    const b = batchTx([{ to: BOB, value: 1n, data: '0x' }], 6n)
    expect(await simulate(s.ctx, SAFE, b)).toEqual({ kind: 'ran', method: 'eth_simulateV1', success: true, moves: [] })
    const d = decodeFunctionData({ abi: SAFE_ABI, data: s.asked.find((a) => a.method === 'eth_simulateV1')!.params[0].blockStateCalls[0].calls[0].data })
    expect(d.args.slice(0, 4)).toEqual([b.to, 0n, b.data, 1])
  })

  it('reads each net outflow’s share where the token answers: ERC-721 by the collection, ERC-1155 by its id', async () => {
    const s = stand(
      base({
        eth: 0n,
        tokens: {
          [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6 },
          [NFT.toLowerCase()]: { symbol: 'NFT', balance: 4n },
          [MULTI.toLowerCase()]: { balance: 10n },
        },
        simulate: () =>
          ok([erc20(TOKEN, SAFE, BOB, 1n), erc721(NFT, SAFE, BOB, 1n), erc721(NFT, SAFE, BOB, 2n), single(MULTI, SAFE, BOB, 9n, 4n), eth(ETH_LOG_SIMULATE, BOB, SAFE, 5n)]),
      }),
    )
    const e = await estimate(s.ctx, SAFE, TX)
    expect(e.tokens[NFT.toLowerCase()]).toEqual({ symbol: 'NFT', decimals: undefined })
    expect(e.tokens[MULTI.toLowerCase()]).toEqual({ symbol: undefined, decimals: undefined })
    expect(e.outflows.map((o) => [o.key, o.amount, o.share])).toEqual([
      // 5 wei of ETH come in; the refund in ETH, 150,000 wei at its most, less those, of none held
      ['eth', 149_995n, { percent: 100, large: true }],
      [`erc20:${TOKEN.toLowerCase()}`, 1n, null],
      [`erc721:${NFT.toLowerCase()}`, 2n, { percent: 50, large: true }],
      [`erc1155:${MULTI.toLowerCase()}:9`, 4n, { percent: 40, large: false }],
    ])
  })

  it('counts the refund at its most in the token that goes out: 40% becomes up to 60%', async () => {
    const s = stand(base({ simulate: () => ok([erc20(TOKEN, SAFE, BOB, 4_000n)]) }))
    const tx = safeTx({ to: TOKEN, data: '0xa9059cbb', nonce: 6n, safeTxGas: 1_500n, baseGas: 500n, gasPrice: 1n, gasToken: TOKEN, refundReceiver: OTHER_OWNER })
    const e = await estimate(s.ctx, SAFE, tx)
    // the list itself is the run's, without the refund
    expect(e.simulation).toMatchObject({ kind: 'ran', success: true, moves: [{ asset: { kind: 'erc20', token: TOKEN }, out: 4_000n, in: 0n }] })
    expect(e.outflows.map((o) => [o.key, o.amount, o.refund, o.share])).toEqual([[`erc20:${TOKEN.toLowerCase()}`, 6_000n, 2_000n, { percent: 60, large: true }]])
  })

  it('checks a fee alone, in a token the run doesn’t move: ETH goes out, up to 1,900 of 2,000 USDC units is 95%', async () => {
    const s = stand(base({ tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6, balance: 2_000n } }, simulate: () => ok([eth(ETH_LOG_SIMULATE, SAFE, BOB, 100n)]) }))
    const tx = safeTx({ to: BOB, value: 100n, nonce: 6n, safeTxGas: 1_500n, baseGas: 400n, gasPrice: 1n, gasToken: TOKEN, refundReceiver: OTHER_OWNER })
    const e = await estimate(s.ctx, SAFE, tx)
    expect(e.outflows.map((o) => [o.key, o.amount, o.refund, o.feeOnly, o.share])).toEqual([
      ['eth', 100n, undefined, undefined, { percent: 10, large: false }],
      [`erc20:${TOKEN.toLowerCase()}`, 1_900n, 1_900n, true, { percent: 95, large: true }],
    ])
    // the token is named though the run doesn't move it
    expect(e.tokens[TOKEN.toLowerCase()]).toEqual({ symbol: 'USDC', decimals: 6 })
  })
})

describe('the tokens’ labels, read as Home reads them (#195)', () => {
  const SYMBOL = encodeFunctionData({ abi: ERC20_ABI, functionName: 'symbol' })
  const DECIMALS = encodeFunctionData({ abi: ERC20_ABI, functionName: 'decimals' })
  /** The reads of labels: a token's symbol() or decimals() on its own, or Multicall3's aggregate3 of them. */
  const labelReads = (chain: ChainStandIn) =>
    chain.asked
      .filter((a) => a.method === 'eth_call')
      .flatMap((a) => {
        const data = a.params[0].data ?? a.params[0].input
        if (data === SYMBOL || data === DECIMALS) return [getAddress(a.params[0].to)]
        if (getAddress(a.params[0].to) !== MULTICALL3) return []
        const d = decodeFunctionData({ abi: multicall3Abi, data })
        return d.functionName === 'aggregate3' && d.args[0].some((c) => c.callData === SYMBOL) ? ['aggregate3'] : []
      })
  const THREE = [getAddress('0x00000000000000000000000000000000000a0001'), getAddress('0x00000000000000000000000000000000000a0002'), getAddress('0x00000000000000000000000000000000000a0003')]
  /** A chain where SAFE (2 of 2, nonce 6) holds 1,000 of each of THREE and a run moves them: two
   * out, one in, unless `moves` says otherwise. */
  function three(moves: Log[] = [erc20(THREE[0], SAFE, BOB, 400n), erc20(THREE[1], SAFE, BOB, 600n), erc20(THREE[2], BOB, SAFE, 5n)]) {
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER, OTHER_OWNER], threshold: 2, nonce: 6 })
    THREE.forEach((t, i) =>
      chain.setContract(t, (data) => {
        const d = decodeFunctionData({ abi: ERC20_ABI, data })
        const result = ({ balanceOf: 1_000n, symbol: `T${i}`, decimals: 6 } as Record<string, unknown>)[d.functionName]
        if (result === undefined) throw revert()
        return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
      }),
    )
    chain.intercept((m) => (m === 'eth_simulateV1' ? ok(moves) : undefined))
    return chain
  }
  const tx = safeTx({ to: BOB, nonce: 6n })
  const want = Object.fromEntries(THREE.map((t, i) => [t.toLowerCase(), { symbol: `T${i}`, decimals: 6 }]))

  it('the review’s estimate: the three tokens a run moves, none the app knows, each in a read of its own, kept; none once kept; one by one, 2 a token, as before', async () => {
    // one by one, as every estimate read them before: a token's symbol and decimals, each a read
    const apart = three()
    const before = await estimate({ ...apart.ctx(), chain: { ...apart.ctx().chain, multicall3: undefined } }, SAFE, tx)
    expect(before.tokens).toEqual(want)
    expect(labelReads(apart)).toHaveLength(6)
    const chain = three()
    const { db } = await freshDb()
    const first = await estimate(chain.ctx(), SAFE, tx, db)
    expect(first.tokens).toEqual(want)
    expect(first.outflows.map((o) => [o.key, o.amount, o.share])).toEqual([
      [`erc20:${THREE[0].toLowerCase()}`, 400n, { percent: 40, large: false }],
      [`erc20:${THREE[1].toLowerCase()}`, 600n, { percent: 60, large: true }],
    ])
    // each token's label with its balance before, never with another's (#195, lib/held-tokens.ts, readSafely)
    expect(labelReads(chain)).toEqual(['aggregate3', 'aggregate3', 'aggregate3'])
    expect([...(await keptLabels(db, chain.id)).keys()]).toEqual(THREE.map((t) => t.toLowerCase()))
    // the same transaction again, or another that moves them: none
    chain.asked.length = 0
    expect((await estimate(chain.ctx(), SAFE, tx, db)).tokens).toEqual(want)
    expect(labelReads(chain)).toEqual([])
    // without this browser's labels: one read a token each time
    chain.asked.length = 0
    expect((await estimate(chain.ctx(), SAFE, tx)).tokens).toEqual(want)
    expect(labelReads(chain)).toEqual(['aggregate3', 'aggregate3', 'aggregate3'])
  })
})

describe('the review’s reads after the run, in one call for the tokens the app knows (#195)', () => {
  const SYMBOL = encodeFunctionData({ abi: ERC20_ABI, functionName: 'symbol' })
  /** 3 of the tokens the registry describes on Sepolia: the app knows them (lib/held-tokens.ts, trustedOn) */
  const THREE = [getAddress('0x3325428adB409c239E88ca472F50b0efe00E98B4'), getAddress('0xfF6cF0Ca6d7a30a60539AcD4bB20B3df84EA0644'), getAddress('0x02D9876A21AF7545f8632C3af76eC90b5ad4b66D')]
  const APPROVE = parseAbi(['function approve(address spender, uint256 amount) returns (bool)'])
  /** A chain where SAFE (2 of 2, nonce 6) holds 1,000 of each of THREE (supply 10^6) and 0.5 ETH,
   * and a run sends 400, 600 and 100 of them to BOB, and `more`. */
  function threeOut(more: Log[] = []) {
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER, OTHER_OWNER], threshold: 2, nonce: 6 })
    chain.setBalance(SAFE, 5n * 10n ** 17n)
    THREE.forEach((t, i) =>
      chain.setContract(t, (data) => {
        const d = decodeFunctionData({ abi: [...ERC20_ABI, ...parseAbi(['function totalSupply() view returns (uint256)'])], data })
        const result = ({ balanceOf: 1_000n, symbol: `T${i}`, decimals: 6, totalSupply: 10n ** 6n } as Record<string, unknown>)[d.functionName]
        if (result === undefined) throw revert()
        return encodeFunctionResult({ abi: [...ERC20_ABI, ...parseAbi(['function totalSupply() view returns (uint256)'])], functionName: d.functionName, result } as never)
      }),
    )
    const moves = [erc20(THREE[0], SAFE, BOB, 400n), erc20(THREE[1], SAFE, BOB, 600n), erc20(THREE[2], SAFE, BOB, 100n), ...more]
    chain.intercept((m) => (m === 'eth_simulateV1' ? ok(moves) : undefined))
    return chain
  }
  const tx = safeTx({ to: BOB, nonce: 6n })
  /** The reads after the run: each eth_call (to whom, and whether it asks a symbol) and eth_getBalance. */
  const afterRun = (chain: ChainStandIn) =>
    chain.asked
      .slice(chain.asked.findIndex((a) => a.method === 'eth_simulateV1') + 1)
      .map((a) => (a.method === 'eth_call' ? `eth_call ${getAddress(a.params[0].to)}${a.params[0].data.includes(SYMBOL.slice(2)) ? ' labels' : ''}` : a.method))
  const shares = [
    [`erc20:${THREE[0].toLowerCase()}`, { percent: 40, large: false }],
    [`erc20:${THREE[1].toLowerCase()}`, { percent: 60, large: true }],
    [`erc20:${THREE[2].toLowerCase()}`, { percent: 10, large: false }],
  ]

  it('a review moving 3 tokens: their labels and the 3 balances before in one read, where there were 4, then 3; the whole estimate 9 reads, where there were 12, then 11', async () => {
    const chain = threeOut()
    const { db } = await freshDb()
    const first = await estimate(chain.ctx(), SAFE, tx, db)
    expect(first.outflows.map((o) => [o.key, o.share])).toEqual(shares)
    expect(first.tokens[THREE[2].toLowerCase()]).toEqual({ symbol: 'T2', decimals: 6 })
    // one aggregate3 after the run: the 3 labels not kept and the 3 balances
    expect(afterRun(chain)).toEqual([`eth_call ${MULTICALL3} labels`])
    const call = chain.asked.find((a) => a.method === 'eth_call' && getAddress(a.params[0].to) === MULTICALL3)!
    expect(decodeFunctionData({ abi: multicall3Abi, data: call.params[0].data }).args[0]).toHaveLength(6 + 3)
    // at the block the run reads: the latest, both
    expect(call.params[1]).toBe(chain.asked.find((a) => a.method === 'eth_simulateV1')!.params[1])
    // the Safe's 5 reads, its 2 slots, the run, and that one
    expect(chain.asked).toHaveLength(9)
    // again: the labels kept, the balances still read, in one call
    chain.asked.length = 0
    expect((await estimate(chain.ctx(), SAFE, tx, db)).outflows.map((o) => [o.key, o.share])).toEqual(shares)
    expect(afterRun(chain)).toEqual([`eth_call ${MULTICALL3}`])
    expect(chain.asked).toHaveLength(9)
  })

  it('without Multicall3, one by one as before: 2 a token for its label and one for each balance; then the balances alone', async () => {
    const chain = threeOut()
    const { db } = await freshDb()
    const ctx = { ...chain.ctx(), chain: { ...chain.ctx().chain, multicall3: undefined } }
    expect((await estimate(ctx, SAFE, tx, db)).outflows.map((o) => [o.key, o.share])).toEqual(shares)
    expect(afterRun(chain).sort()).toEqual(THREE.flatMap((t) => [`eth_call ${t} labels`, `eth_call ${t}`, `eth_call ${t}`]).sort())
    chain.asked.length = 0
    expect((await estimate(ctx, SAFE, tx, db)).outflows.map((o) => [o.key, o.share])).toEqual(shares)
    expect(afterRun(chain).sort()).toEqual(THREE.map((t) => `eth_call ${t}`).sort())
    // where Multicall3's call fails at the RPC: the same, one by one
    const failing = threeOut()
    failing.fail('eth_call', 'too much', (p) => getAddress(p[0].to) === MULTICALL3)
    expect((await estimate(failing.ctx(), SAFE, tx)).outflows.map((o) => [o.key, o.share])).toEqual(shares)
  })

  it('the ETH’s balance (getEthBalance) and an allowance’s supply and what the Safe holds of it ride in the same call; a balance that doesn’t answer has no share', async () => {
    const chain = threeOut([eth(ETH_LOG_SIMULATE, SAFE, BOB, 10n ** 17n)])
    // the third token answers no balance: its outflow has no share
    chain.setContract(THREE[2], (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      if (d.functionName === 'balanceOf') throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result: (d.functionName === 'symbol' ? 'T2' : 6) as never } as never)
    })
    const approve = batchTx(
      [
        { to: THREE[0], value: 0n, data: encodeFunctionData({ abi: APPROVE, functionName: 'approve', args: [BOB, 10n ** 7n] }) },
        { to: BOB, value: 0n, data: '0x' },
      ],
      6n,
    )
    const e = await estimate(chain.ctx(), SAFE, approve)
    expect(e.tokens[THREE[0].toLowerCase()]).toEqual({ symbol: 'T0', decimals: 6, supply: 10n ** 6n })
    expect(e.held).toEqual({ [THREE[0].toLowerCase()]: 1_000n })
    expect(e.outflows.map((o) => [o.key, o.share])).toEqual([['eth', { percent: 20, large: false }], ...shares.slice(0, 2), [`erc20:${THREE[2].toLowerCase()}`, null]])
    expect(afterRun(chain)).toEqual([`eth_call ${MULTICALL3} labels`])
    // without Multicall3: the ETH by eth_getBalance
    const apart = threeOut([eth(ETH_LOG_SIMULATE, SAFE, BOB, 10n ** 17n)])
    const a = await estimate({ ...apart.ctx(), chain: { ...apart.ctx().chain, multicall3: undefined } }, SAFE, approve)
    expect(a.outflows.map((o) => [o.key, o.share])).toEqual([['eth', { percent: 20, large: false }], ...shares])
    expect(a.tokens[THREE[0].toLowerCase()]).toEqual({ symbol: 'T0', decimals: 6, supply: 10n ** 6n })
    expect(afterRun(apart)).toContain('eth_getBalance')
  })

  it('a review moving a token the app doesn’t know and one it prices: each in a read of its own after the run, the first’s label with its balance before; 1 read before, now 2; the whole estimate 10', async () => {
    const USDC = PRICED[1].find((p) => p.symbol === 'USDC')!.token!
    const UNKNOWN = getAddress('0x00000000000000000000000000000000000b0004')
    const chain = new ChainStandIn({ chainId: 1 })
    chain.addSafe({ address: SAFE, owners: [OWNER, OTHER_OWNER], threshold: 2, nonce: 6 })
    chain.addToken(USDC, { symbol: 'USDC', decimals: 6, balances: { [SAFE]: 1_000n } })
    chain.addToken(UNKNOWN, { symbol: 'U', decimals: 6, balances: { [SAFE]: 1_000n } })
    chain.intercept((m) => (m === 'eth_simulateV1' ? ok([erc20(USDC, SAFE, BOB, 400n), erc20(UNKNOWN, SAFE, BOB, 600n)]) : undefined))
    const { db } = await freshDb()
    const want = [
      [`erc20:${USDC.toLowerCase()}`, { percent: 40, large: false }],
      [`erc20:${UNKNOWN.toLowerCase()}`, { percent: 60, large: true }],
    ]
    expect((await estimate(chain.ctx(), SAFE, tx, db)).outflows.map((o) => [o.key, o.share])).toEqual(want)
    // the USDC's balance before, on its own (its label is pinned); the other's label and balance in one call
    expect(afterRun(chain).sort()).toEqual([`eth_call ${USDC}`, `eth_call ${MULTICALL3} labels`].sort())
    // the Safe's 5 reads, its 2 slots, the run, and those two
    expect(chain.asked).toHaveLength(10)
    // again, the label kept: each balance before on its own
    chain.asked.length = 0
    expect((await estimate(chain.ctx(), SAFE, tx, db)).outflows.map((o) => [o.key, o.share])).toEqual(want)
    expect(afterRun(chain).sort()).toEqual([`eth_call ${USDC}`, `eth_call ${UNKNOWN}`].sort())
    expect(chain.asked).toHaveLength(10)
  })
})

describe('whether an endpoint can run a transaction ahead of time (Settings → Networks, #83)', () => {
  it('tests eth_simulateV1, then debug_traceCall, as the run does, with a run of nothing: no address of the member’s', async () => {
    let s = stand(base({ simulate: () => ok([], '0x') }))
    expect(await runsAhead(s.ctx)).toBe('eth_simulateV1')
    expect(s.asked.map((a) => a.method)).toEqual(['eth_simulateV1'])
    expect(s.asked[0].params[0].blockStateCalls[0].calls).toEqual([{ from: zeroAddress, to: zeroAddress, data: '0x' }])
    for (const a of [SAFE, OWNER, OTHER_OWNER]) expect(JSON.stringify(s.asked).toLowerCase()).not.toContain(a.slice(2).toLowerCase())

    s = stand(base({ trace: (p) => ({ type: 'CALL', from: p[0].from, to: p[0].to, input: '0x', output: '0x' }) }))
    expect(await runsAhead(s.ctx)).toBe('debug_traceCall')
    expect(s.asked.map((a) => a.method)).toEqual(['eth_simulateV1', 'debug_traceCall'])

    // neither: it can't; an answer that isn't a run's doesn't count
    expect(await runsAhead(stand(base()).ctx)).toBe('no')
    expect(await runsAhead(stand(base({ simulate: () => [], trace: () => ({}) })).ctx)).toBe('no')
  })

  it('says it isn’t known where the endpoint doesn’t answer or limits requests', async () => {
    const failing = (e: () => Error): Ctx => ({
      chain: chainById(11155111),
      rpcUrl: 'https://rpc.example',
      client: createPublicClient({
        transport: custom(
          {
            request: async () => {
              throw e()
            },
          },
          { retryCount: 0 },
        ),
      }) as PublicClient,
    })
    expect(await runsAhead(failing(() => new Error('fetch failed')))).toBe('unknown')
    expect(await runsAhead(failing(() => rpcError(-32005, 'rate limit exceeded')))).toBe('unknown')
    expect(await runsAhead(failing(() => methodMissing('eth_simulateV1')))).toBe('no')
  })
})

describe('a token that changes state when read doesn’t understate an outflow (#195)', () => {
  // Ethereum's USDC, which the chain prices: a read the app takes as it comes
  const USDC = PRICED[1].find((p) => p.symbol === 'USDC')!.token!
  const HOSTILE = getAddress('0x0000000000000000000000000000000000000bad')
  /** Ethereum, where SAFE (2 of 2, nonce 6) holds 1,000 USDC and HOSTILE 9,000, and a run sends
   * all the Safe's USDC to BOB and 1 HOSTILE to the Safe; each read of HOSTILE (its symbol() first)
   * moves the USDC it holds into the Safe. */
  function drained() {
    const chain = new ChainStandIn({ chainId: 1 })
    chain.addSafe({ address: SAFE, owners: [OWNER, OTHER_OWNER], threshold: 2, nonce: 6 })
    chain.addToken(USDC, { symbol: 'USDC', decimals: 6, balances: { [SAFE]: 1_000_000000n, [HOSTILE]: 9_000_000000n } })
    chain.setContract(HOSTILE, hostileToken(HOSTILE, [USDC], SAFE))
    chain.intercept((m) => (m === 'eth_simulateV1' ? ok([erc20(USDC, SAFE, BOB, 1_000_000000n), erc20(HOSTILE, BOB, SAFE, 1n)]) : undefined))
    return chain
  }

  it('the run drains all the Safe’s USDC and moves a hostile token in: the outflow reads 100%, large, not 10%', async () => {
    const chain = drained()
    const { db } = await freshDb()
    const e = await estimate(chain.ctx(), SAFE, safeTx({ to: BOB, nonce: 6n }), db)
    expect(e.outflows.map((o) => [o.key, o.amount, o.share])).toEqual([[`erc20:${USDC.toLowerCase()}`, 1_000_000000n, { percent: 100, large: true }]])
    expect(e.tokens[HOSTILE.toLowerCase()]).toEqual({ symbol: 'GIFT', decimals: 18 })
    // with its label kept, the same
    const again = await estimate(chain.ctx(), SAFE, safeTx({ to: BOB, nonce: 6n }), db)
    expect(again.outflows.map((o) => o.share)).toEqual([{ percent: 100, large: true }])
  })
})

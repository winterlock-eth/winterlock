// The submitting strip's last word (lib/site-done.ts): what a site's transaction did, only where the
// call as the wallet reads it and what its receipt's logs show moved agree; else "done". The calls
// are real descriptions of the bundled registry; the receipts are stand-ins.

import { type Address, type Hex, encodeAbiParameters, encodeFunctionData, erc20Abi, getAddress, pad, parseAbi, toEventSelector, toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import * as clear from '../src/lib/erc7730'
import { batchTx, safeTx } from '../src/lib/safe'
import { doneWord } from '../src/lib/site-done'

const SEPOLIA = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const BOB = getAddress('0x0000000000000000000000000000000000000b0b')
const POOL = getAddress('0x0000000000000000000000000000000000009001')
const USDC = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const FROST = getAddress('0x000000000000000000000000000000000000f057')
const RELAYER = getAddress('0x00000000000000000000000000000000000fee00')
/** in the registry on Sepolia as "Swap token", a deposit whose other side comes on another chain */
const LAYERSWAP = getAddress('0x805463c27e8d59fee436f3160904e52ca26ba74b')

const moved = (token: Address, from: Address, to: Address, amount: bigint) => ({
  address: token,
  topics: [toEventSelector('Transfer(address,address,uint256)'), pad(from), pad(to)] as string[],
  data: encodeAbiParameters([{ type: 'uint256' }], [amount]) as string,
})
const OUT = moved(USDC, SAFE, POOL, 25_000000n)
const IN = moved(FROST, POOL, SAFE, 10n ** 18n)

const say = (tx: Parameters<typeof safeTx>[0], logs: ReturnType<typeof moved>[]) => doneWord(SEPOLIA, SAFE, safeTx(tx), logs)
const call = (to: Address, data: Hex, value = 0n) => ({ to, data, value, nonce: 5n })

describe('sent', () => {
  it('a plain transfer of ETH, or of a token whose Transfer to the recipient the receipt has', async () => {
    expect(await say({ to: BOB, value: 1n, nonce: 5n }, [])).toBe('sent')
    const transfer = call(USDC, encodeFunctionData({ abi: erc20Abi, functionName: 'transfer', args: [BOB, 5n] }))
    expect(await say(transfer, [moved(USDC, SAFE, BOB, 5n)])).toBe('sent')
    // the fee in the same token went out, the transfer's own didn't show
    expect(await say(transfer, [moved(USDC, SAFE, RELAYER, 5n)])).toBe('done')
    expect(await say({ to: SAFE, value: 1n, nonce: 5n }, [])).toBe('done')
  })
})

describe('swapped and staked', () => {
  const swap = encodeFunctionData({ abi: parseAbi(['function swap(uint256 a, uint256 b)']), args: [1n, 2n] })
  let reads: string | undefined
  beforeEach(() => {
    // how the registry describes the call; the rest of it is its own test's (erc7730.test.ts)
    vi.spyOn(clear, 'readCall').mockImplementation(((_r: unknown, _c: number, tx: { to: Address }) =>
      reads === undefined ? { why: 'none' } : { reading: { to: tx.to, key: 'k', intent: reads, lines: [], warnings: [] } }) as never)
  })
  afterEach(() => vi.restoreAllMocks())
  const as = (intent: string | undefined, logs: ReturnType<typeof moved>[], value = 0n) => {
    reads = intent
    return say(call(POOL, swap, value), logs)
  }

  it('a call described as a swap, one asset out and another in; ETH out counts by its value', async () => {
    for (const intent of ['Swap', 'swap', 'Swap on Ekubo', 'Swap tokens via TeraSwap']) expect(await as(intent, [OUT, IN]), intent).toBe('swapped')
    expect(await as('Swap', [IN], 10n ** 16n)).toBe('swapped')
  })

  it('a call that only looks like a swap is done: a function named swap, or moves like one, with no description', async () => {
    expect(await as(undefined, [OUT, IN])).toBe('done')
    expect(await as('Deposit', [OUT, IN])).toBe('done')
  })

  it('a described swap whose other side the receipt doesn’t show, or one to another chain, is done', async () => {
    expect(await as('Swap', [OUT])).toBe('done')
    expect(await as('Swap', [IN])).toBe('done')
    for (const intent of ['Swap & Bridge via Across', 'Cross-chain swap', 'Swap signer', 'Swap to variable', 'Swap adapter priority']) expect(await as(intent, [OUT, IN]), intent).toBe('done')
  })

  it('a call described as staking, with something out; never unstaking, nor the relayer’s fee alone', async () => {
    expect(await as('Stake ETH', [], 32n)).toBe('staked')
    expect(await as('Stake UMA', [OUT])).toBe('staked')
    expect(await as('Stake UMA', [])).toBe('done')
    for (const intent of ['Unstake ETH', 'Claim unstaked ETH', 'Create and Stake', 'Claim and stake rewards']) expect(await as(intent, [OUT]), intent).toBe('done')
    reads = 'Stake UMA'
    expect(await say({ ...call(POOL, swap), refundReceiver: RELAYER, gasPrice: 1n }, [moved(USDC, SAFE, RELAYER, 3n)])).toBe('done')
  })
})

it('done: a batch, an approval, a call the registry doesn’t describe, and a real “Swap token” deposit for another chain', async () => {
  const approve = encodeFunctionData({ abi: erc20Abi, functionName: 'approve', args: [POOL, 5n] })
  expect(await say(call(USDC, approve), [])).toBe('done')
  expect(await say(call(POOL, '0x12345678'), [OUT, IN])).toBe('done')
  expect(await doneWord(SEPOLIA, SAFE, batchTx([call(USDC, approve), { to: BOB, value: 1n, data: '0x' }], 5n), [OUT, IN])).toBe('done')
  const deposit = encodeFunctionData({ abi: parseAbi(['function depositERC20(bytes32 id, address token, address receiver, uint256 amount)']), args: [toHex(1, { size: 32 }), USDC, POOL, 5n] })
  const read = clear.readCall(await clear.registry(), SEPOLIA, { from: SAFE, ...call(LAYERSWAP, deposit) })
  expect('reading' in read && read.reading.intent).toBe('Swap token')
  expect(await say(call(LAYERSWAP, deposit), [OUT])).toBe('done')
})

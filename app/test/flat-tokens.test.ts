import { existsSync, readFileSync } from 'node:fs'
import {
  type Address, type Hex, encodeAbiParameters, encodeFunctionData, getAddress, keccak256, parseAbi, parseAbiParameters, parseEther,
  parseEventLogs, toHex, zeroAddress, zeroHash,
} from 'viem'
import { afterEach, expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, type UseRecord, all, putSetting } from '../src/lib/db'
import { FLAT_CHAIN_PARAMS } from '../src/lib/flat-chain-params'
import { enrollFlatTree } from '../src/lib/flat-d6'
import { type FlatIntent, checkedIntent, intentTx, loadIntent, storeIntent } from '../src/lib/flat-intent'
import {
  type FlatAccount, type Local, cancelPendingFlat, connectFlat, flatPayment, lastFlatOutcome, readFlat, readPendingFlat,
  resolveFlatPayment, resumeFlatPayment, setupFlat,
  doneInBlock, donePayments,
} from '../src/lib/flat-owner'
import { type FlatQuote, withFlatRefund } from '../src/lib/flat-relay'
import { type FlatToken, LOCAL_TEST_TOKEN, flatTokenBalances, flatTokens, listedToken, listedTokens, setFlatTokens } from '../src/lib/flat-tokens'
import { PRICED } from '../src/lib/prices'
import { reviewCall, reviewTransfer, transferIntent } from '../src/lib/flat-transfer'
import type { Core } from '../src/lib/keylog'
import { ERC20_ABI, SAFE_ABI, cancelTx, execCalldata, fromService, safeTx } from '../src/lib/safe'
import { SENTINEL, SLOTS, slotAddress } from '../src/lib/safe-settings'
import { FALSE_TOKEN_ABI, FALSE_TOKEN_CODE } from './false-token'
import { directCore, freshDb, randAddress, wasm } from './flat-helpers'
import shared from '../../contracts/flat-tokens.json'

const TST = LOCAL_TEST_TOKEN
const address = (n: number) => getAddress(toHex(n, { size: 20 }))
const wallet: FlatAccount = { owner: address(0x66), safe: address(0x77), balance: parseEther('1'), nonce: 3n, registration: zeroHash }
const to = address(0xab)
const transfer = (recipient: Address, amount: bigint) => encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [recipient, amount] })

afterEach(() => {
  setFlatTokens(31337, [TST])
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

it('lists the local test token on Anvil 31337 only, and only valid tokens once each', () => {
  expect(flatTokens(31337)).toEqual([TST])
  expect(flatTokens(31338)).toEqual([])
  expect(flatTokens(11155111).map(t => t.symbol)).toEqual(['USDC'])
  expect(listedTokens(31337)).toEqual([{ address: TST.address, symbol: 'TST', decimals: 6 }])
  expect(listedToken(31337, TST.address.toLowerCase() as Address)).toEqual(TST)
  expect(listedToken(1, TST.address)).toBeUndefined()
  for (const bad of [{ symbol: 'ETH' }, { symbol: 'T ST' }, { symbol: '' }, { decimals: 37 }, { decimals: 1.5 }, { address: '0x12' as Address }])
    expect(() => setFlatTokens(5, [{ ...TST, ...bad }])).toThrow()
  expect(() => setFlatTokens(5, [TST, { ...TST, address: TST.address.toLowerCase() as Address }])).toThrow('twice')
  expect(flatTokens(5)).toEqual([])
})

it('lists the same tokens as the signer phone (contracts/flat-tokens.json), the local one marked for its lab build', () => {
  // the app's own chains too, read from its source: the map isn't exported
  const listed = [...readFileSync('src/lib/flat-tokens.ts', 'utf8').matchAll(/^  (\d+): '0x/gm)].map(m => m[1])
  expect(listed).toHaveLength(6)
  const chains = new Set([...Object.keys(shared), ...listed, '31337', '31338'])
  for (const chain of chains) {
    const phone = (shared as Record<string, (FlatToken & { labOnly?: true })[]>)[chain] ?? []
    expect(phone.map(({ labOnly, ...token }) => token), chain).toEqual(flatTokens(Number(chain)))
    expect(phone.every(t => !!t.labOnly === (chain === '31337')), chain).toBe(true)
  }
})

it('lists Circle’s native USDC alone on Ethereum, Arbitrum One and Base, at the address the prices use, and its test USDC on the test networks', () => {
  for (const chain of [1, 42161, 8453]) {
    const usdc = PRICED[chain].find((t) => t.symbol === 'USDC')!
    expect(flatTokens(chain)).toEqual([{ address: usdc.token, symbol: 'USDC', decimals: usdc.decimals }])
    expect(listedToken(chain, usdc.token!.toLowerCase() as Address)).toEqual(flatTokens(chain)[0])
    expect(listedToken(chain, TST.address)).toBeUndefined()
  }
  // no other public network
  expect(flatTokens(10)).toEqual([])
  // the test networks: Circle's test USDC, the first balance a relayer gives a new Safe there
  expect(flatTokens(11155111)).toEqual([{ address: '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238', symbol: 'USDC', decimals: 6 }])
  expect(flatTokens(421614)).toEqual([{ address: '0x75faf114eafb1BDbe2F0316DF893fd58CE46AA4d', symbol: 'USDC', decimals: 6 }])
  expect(flatTokens(84532)).toEqual([{ address: '0x036CbD53842c5426634e7929541eC2318f3dCF7e', symbol: 'USDC', decimals: 6 }])
  expect(flatTokens(8453)[0].address).toBe('0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913')
})

it('builds exactly transfer(address,uint256) in the token’s units at the displayed nonce', () => {
  for (const bad of ['0', '1.0000001', '1e6', '-1', '', '0x10', '0.0000000'])
    expect(() => transferIntent(wallet, to, bad, TST)).toThrow()
  expect(() => transferIntent(wallet, to, '1.0000001', TST)).toThrow('6 decimal places')
  expect(() => transferIntent(wallet, TST.address, '1', TST)).toThrow('token')
  for (const bad of [wallet.safe, wallet.owner, zeroAddress]) expect(() => transferIntent(wallet, bad, '1', TST)).toThrow()
  const { intent, tx, tree } = transferIntent(wallet, to.toLowerCase(), '2.5', TST)
  expect(intent).toEqual({ kind: 'erc20', nonce: 3n, token: TST, to, amount: 2_500_000n })
  expect(tx).toEqual(safeTx({ to: TST.address, nonce: 3n, data: transfer(to, 2_500_000n) }))
  expect(tree).toBeUndefined()
  // The ETH balance does not bound a token amount.
  expect(transferIntent(wallet, to, '1000', TST).intent).toMatchObject({ amount: 1_000_000_000n })
  expect(transferIntent(wallet, to, '1').intent).toEqual({ kind: 'eth', nonce: 3n, to, value: parseEther('1') })
  expect(() => transferIntent(wallet, to, '1.0000000000000000001')).toThrow('18 decimal places')
  const whole = { ...TST, decimals: 0 }
  setFlatTokens(31337, [whole])
  expect(() => transferIntent(wallet, to, '1.5', whole)).toThrow('whole')
  expect(transferIntent(wallet, to, '15', whole).intent).toMatchObject({ amount: 15n })
})

it('refuses unlisted tokens, other recipients of a token and calls to the Safe', () => {
  const pay = (changes: object): FlatIntent => ({ kind: 'erc20', nonce: 3n, token: TST, to, amount: 1n, ...changes })
  for (const token of [{ ...TST, decimals: 18 }, { ...TST, symbol: 'USDC' }, { ...TST, address: randAddress() }])
    expect(() => checkedIntent(31337, wallet, pay({ token }))).toThrow('list')
  expect(() => checkedIntent(1, wallet, pay({}))).toThrow('list')
  for (const bad of [zeroAddress, wallet.safe, wallet.owner, TST.address])
    expect(() => checkedIntent(31337, wallet, pay({ to: bad }))).toThrow('recipient')
  for (const amount of [0n, -1n, 2n ** 256n]) expect(() => checkedIntent(31337, wallet, pay({ amount }))).toThrow('amount')
  expect(checkedIntent(31337, wallet, pay({ to: to.toLowerCase(), token: { ...TST, address: TST.address.toLowerCase() } })))
    .toEqual(pay({}))
  const call = (changes: object): FlatIntent => ({ kind: 'call', nonce: 3n, to, value: 0n, data: '0xABCD', ...changes })
  expect(checkedIntent(31337, wallet, call({}))).toEqual(call({ data: '0xabcd' }))
  // Never to the Safe or its owner: a call there could change the Safe's policy.
  expect(() => checkedIntent(31337, wallet, call({ to: wallet.owner }))).toThrow('owner')
  for (const bad of [{ to: wallet.safe }, { to: zeroAddress }, { data: '0xabc' }, { data: 'abcd' }, { value: -1n }])
    expect(() => checkedIntent(31337, wallet, call(bad))).toThrow()
  expect(() => checkedIntent(31337, wallet, { kind: 'delegatecall', nonce: 3n } as unknown as FlatIntent)).toThrow('Unknown')
  expect(() => checkedIntent(31337, wallet, { kind: 'eth', nonce: 3n, to: wallet.owner, value: 1n })).toThrow('direct local')
})

it('keeps each intent with its signed transaction and reads older ETH records', () => {
  const safe = wallet.safe
  const intents: FlatIntent[] = [
    { kind: 'eth', nonce: 3n, to, value: 5n },
    { kind: 'erc20', nonce: 3n, token: TST, to, amount: 7n },
    { kind: 'call', nonce: 3n, to, value: 1n, data: '0x1234' },
    { kind: 'cancel', nonce: 3n },
  ]
  for (const intent of intents) {
    const stored = JSON.parse(JSON.stringify(storeIntent(intent)))
    const quote = { safeTxGas: 1n, baseGas: 2n, receiver: to } as FlatQuote
    expect(loadIntent(stored, withFlatRefund(intentTx(intent, safe), quote), safe)).toEqual(intent)
  }
  const erc20 = intents[1]
  const other = storeIntent({ ...erc20, amount: 8n } as FlatIntent)
  expect(() => loadIntent(other, intentTx(erc20, safe), safe)).toThrow('does not match')
  expect(() => loadIntent(storeIntent(intents[2]), intentTx({ ...intents[2], to: randAddress() } as FlatIntent, safe), safe)).toThrow('does not match')
  expect(loadIntent(undefined, safeTx({ to, value: 5n, nonce: 3n }), safe)).toEqual(intents[0])
  expect(loadIntent(undefined, cancelTx(safe, 3n), safe)).toEqual(intents[3])
  expect(() => loadIntent(undefined, intentTx(erc20, safe), safe)).toThrow('bare')
})

// --- Anvil ---

const localTest = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
const RELAY = 'http://127.0.0.1:8547'
const FUNDS = 1_000_000n // 1 TST in the Safe

async function fixture(relay?: string) {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client, account, token, deployer } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    vi.restoreAllMocks()
  })
  expect(token).toBe(TST.address)
  const direct = await connectFlat(url)
  const { safe } = await setupFlat(env, manager, direct)
  await direct.send(safe, '0x', parseEther('1'))
  await direct.send(TST.address, transfer(safe, FUNDS))
  if (relay) vi.stubEnv('VITE_FLAT_RELAYER', relay)
  const local = relay ? await connectFlat(url) : direct
  const recipient = randAddress()
  const tokens = (holder: Address, of: Address = TST.address) =>
    client.readContract({ address: of, abi: ERC20_ABI, functionName: 'balanceOf', args: [holder] })
  const pay = (amount: bigint, nonce: bigint, token: FlatToken = TST): FlatIntent => ({ kind: 'erc20', nonce, token, to: recipient, amount })
  // TestToken keeps balanceOf in slot 0.
  const slot = keccak256(encodeAbiParameters(parseAbiParameters('address, uint256'), [safe, 0n]))
  const setFunds = (units: bigint) => client.transport.request({ method: 'anvil_setStorageAt', params: [TST.address, slot, toHex(units, { size: 32 })] })
  const pending = () => readPendingFlat(env, local)
  const latest = () => lastFlatOutcome(db, local.chain, safe)
  const signed = async () => (await all<StatelessRecord>(db, 'stateless')).filter(r => r.kind === 'flat-payment').length
  return {
    client, account, deployer: getAddress(deployer), env, db, manager, local, safe, to: recipient,
    tokens, pay, setFunds, pending, latest, signed,
  }
}

type Fixture = Awaited<ReturnType<typeof fixture>>
type Send = Local['send']

localTest('pays a listed token to a recipient with or without code, and rechecks it under the signing lock', async () => {
  const { env, db, local, safe, to, deployer, tokens, setFunds, latest, signed } = await fixture()
  const wallet = await readFlat(env, local)
  expect(await flatTokenBalances(local, safe)).toEqual([{ token: TST, balance: FUNDS }])
  await expect(reviewTransfer(db, local, wallet, to, '1.000001', TST)).rejects.toThrow('TST balance')
  await expect(reviewTransfer(db, local, wallet, TST.address, '1', TST)).rejects.toThrow('token')
  const review = await reviewTransfer(db, local, wallet, to, '0.25', TST)
  expect(review).toMatchObject({ intent: { kind: 'erc20', nonce: 0n, token: TST, to, amount: 250_000n }, known: false, similar: [], quote: undefined })
  expect(review.tx).toEqual(safeTx({ to: TST.address, nonce: 0n, data: transfer(to, 250_000n) }))
  // The balance changes between review and signing.
  await setFunds(0n)
  await expect(flatPayment(env, local, review.intent, undefined, review.quote, review.tree, review.wallet)).rejects.toThrow('TST balance')
  expect(await signed()).toBe(0)
  await setFunds(FUNDS)
  const receipt = await flatPayment(env, local, review.intent, undefined, review.quote, review.tree, review.wallet)
  expect(receipt.status).toBe('success')
  expect(await tokens(to)).toBe(250_000n)
  expect(await tokens(safe)).toBe(FUNDS - 250_000n)
  expect(await latest()).toMatchObject({ status: 'paid', nonce: '0', payment: { kind: 'erc20', to, value: '250000', token: TST } })
  // A token recipient may have code: here the CREATE2 deployer.
  const next = await readFlat(env, local)
  const before = await tokens(deployer)
  const coded = await reviewTransfer(db, local, next, deployer, '0.000001', TST)
  await flatPayment(env, local, coded.intent, undefined, coded.quote, coded.tree, coded.wallet)
  expect(await tokens(deployer)).toBe(before + 1n)
  expect(await signed()).toBe(2)
  await putSetting(db, 'warnlist:updated', [{ name: 'Local', date: '2026-03-01', domains: [], addresses: [to] }])
  await expect(reviewTransfer(db, local, await readFlat(env, local), to, '0.1', TST)).rejects.toThrow('warning list')
})

localTest('reviews a contract call from the Safe and refuses one that reverts before signing', async () => {
  const { env, db, local, safe, client, latest, signed } = await fixture()
  const wallet = await readFlat(env, local)
  const spender = randAddress()
  const approve = encodeFunctionData({ abi: ERC20_ABI, functionName: 'approve', args: [spender, 5n] })
  await expect(reviewCall(db, local, wallet, { to: safe, value: 0n, data: '0x' })).rejects.toThrow('this Safe')
  await expect(reviewCall(db, local, wallet, { to: TST.address, value: parseEther('2'), data: approve })).rejects.toThrow('balance')
  await expect(reviewCall(db, local, wallet, { to: TST.address, value: 0n, data: transfer(spender, FUNDS + 1n) })).rejects.toThrow('fails')
  const review = await reviewCall(db, local, wallet, { to: TST.address, value: 0n, data: approve })
  expect(review.intent).toEqual({ kind: 'call', nonce: 0n, to: TST.address, value: 0n, data: approve })
  await flatPayment(env, local, review.intent, undefined, review.quote, review.tree, review.wallet)
  const allowance = await client.readContract({
    address: TST.address, abi: parseAbi(['function allowance(address, address) view returns (uint256)']), functionName: 'allowance', args: [safe, spender],
  })
  expect(allowance).toBe(5n)
  expect(await latest()).toMatchObject({ status: 'paid', payment: { kind: 'call', to: TST.address, value: '0' } })
  expect(await signed()).toBe(1)
})

localTest('refuses a call to the Safe’s owner, fallback handler, guard or modules, also before resubmitting', async () => {
  const { env, db, local, client, safe, pending, signed } = await fixture()
  const wallet = await readFlat(env, local)
  const data = encodeFunctionData({ abi: ERC20_ABI, functionName: 'approve', args: [randAddress(), 1n] })
  const call = (to: Address): FlatIntent => ({ kind: 'call', nonce: 0n, to, value: 0n, data })
  const store = async (slot: Hex, value: Address) => {
    await client.transport.request({ method: 'anvil_setStorageAt', params: [safe, slot, encodeAbiParameters(parseAbiParameters('address'), [value])] })
    await client.transport.request({ method: 'anvil_mine', params: ['0x1'] })
  }
  // Safe 1.4.1 keeps its modules as a linked list in slot 1, from SENTINEL back to SENTINEL.
  const moduleSlot = (key: Address) => keccak256(encodeAbiParameters(parseAbiParameters('address, uint256'), [key, 1n]))
  const enable = async (module: Address) => {
    await store(moduleSlot(module), SENTINEL)
    await store(moduleSlot(SENTINEL), module)
  }
  await expect(flatPayment(env, local, call(wallet.owner))).rejects.toThrow('owner')
  const handler = slotAddress(await client.getStorageAt({ address: safe, slot: SLOTS.fallbackHandler }))!
  expect(handler).toMatch(/^0x/)
  await expect(reviewCall(db, local, wallet, { to: handler, value: 0n, data: '0x' })).rejects.toThrow('fallback handler')
  await expect(flatPayment(env, local, call(handler))).rejects.toThrow('fallback handler')
  const guard = randAddress()
  await store(SLOTS.guard as Hex, guard)
  await expect(flatPayment(env, local, call(guard))).rejects.toThrow('guard, modules')
  await store(SLOTS.guard as Hex, zeroAddress)
  const module = randAddress()
  await enable(module)
  await expect(flatPayment(env, local, call(module))).rejects.toThrow('guard, modules')
  await store(moduleSlot(module), zeroAddress)
  await store(moduleSlot(SENTINEL), SENTINEL)
  expect(await signed()).toBe(0)
  expect(await pending()).toBeUndefined()
  // Signed while the token was no module, then the token becomes one: no resubmission.
  const dropped = { ...local, send: (async () => { throw new Error('dropped before delivery') }) as Send }
  await expect(flatPayment(env, dropped, call(TST.address))).rejects.toThrow('dropped before delivery')
  expect(await signed()).toBe(1)
  await enable(TST.address)
  const simulate = vi.spyOn(local.client, 'call')
  await expect(resumeFlatPayment(env, local)).rejects.toThrow('guard, modules')
  expect(simulate).not.toHaveBeenCalled()
  expect((await pending())?.intent).toEqual(call(TST.address))
})

localTest('retries the exact signed token payment after a lost response, without signing again', async () => {
  const { env, local, safe, to, tokens, pay, pending, latest, signed } = await fixture()
  const sent: Hex[] = []
  const dropped = { ...local, send: (async (_to, data) => { sent.push(data); throw new Error('dropped before delivery') }) as Send }
  await expect(flatPayment(env, dropped, pay(100n, 0n))).rejects.toThrow('dropped before delivery')
  expect((await pending())?.intent).toEqual(pay(100n, 0n))
  await expect(flatPayment(env, local, pay(100n, 0n))).rejects.toThrow('pending payment')
  const lost = { ...local, send: (async (...args) => {
    sent.push(args[1])
    await local.send(...args)
    throw new Error('lost response')
  }) as Send }
  await expect(resumeFlatPayment(env, lost)).rejects.toThrow('lost response')
  expect(sent).toHaveLength(2)
  expect(sent[1]).toBe(sent[0])
  expect(await tokens(to)).toBe(100n)
  // The nonce is used: find the receipt instead of sending again.
  const receipt = await resumeFlatPayment(env, lost)
  expect(sent).toHaveLength(2)
  expect(receipt.status).toBe('success')
  expect(await pending()).toBeUndefined()
  expect(await latest()).toMatchObject({ status: 'paid', nonce: '0', payment: { kind: 'erc20', to, value: '100' } })
  // The same after a lost response, by reading the chain.
  await expect(flatPayment(env, lost, pay(50n, 1n))).rejects.toThrow('lost response')
  expect(await resolveFlatPayment(env, local, (await pending())!.hash)).toMatchObject({ status: 'paid', payment: { value: '50' } })
  expect(await tokens(to)).toBe(150n)
  expect(await tokens(safe)).toBe(FUNDS - 150n)
  expect(await signed()).toBe(2)
})

localTest('a reverted token transfer stays pending until a same-nonce cancellation', async () => {
  const { env, local, safe, to, tokens, pay, setFunds, pending, latest } = await fixture()
  const sent: Hex[] = []
  // The Safe's balance goes after the simulation: the Safe reverts the whole transaction.
  const reverted = { ...local, send: (async (...args) => {
    sent.push(args[1])
    await setFunds(0n)
    return local.send(...args)
  }) as Send }
  await expect(flatPayment(env, reverted, pay(100n, 0n))).rejects.toThrow()
  const { hash } = (await pending())!
  await expect(resolveFlatPayment(env, local, hash)).rejects.toThrow('still open')
  await expect(resumeFlatPayment(env, local)).rejects.toThrow('TST balance')
  await expect(flatPayment(env, local, cancelTx(safe, 0n))).rejects.toThrow('pending payment')
  await cancelPendingFlat(env, local, hash)
  expect(await pending()).toBeUndefined()
  expect(await latest()).toMatchObject({ status: 'cancelled', hash, nonce: '0' })
  // With the funds back, the original signed bytes can no longer execute.
  await setFunds(FUNDS)
  await expect(local.send(safe, sent[0])).rejects.toThrow()
  expect(await tokens(to)).toBe(0n)
})

localTest('through a relayer, a token transfer or call that reverts at execution fails and uses the nonce', async () => {
  const f = await fixture(RELAY)
  const { env, local, client, account, safe, to, tokens, pay, setFunds, pending, latest } = f
  const { registration } = await readFlat(env, local)
  const receiver = randAddress()
  const drainAt = new Set<string>()
  const fetch = globalThis.fetch
  vi.stubGlobal('fetch', async (input: string, init?: RequestInit) => {
    if (!String(input).startsWith(RELAY)) return fetch(input, init)
    if (init?.method !== 'POST') return Response.json({ error: 'missing' }, { status: 404 })
    const { safeTx, signatures, chainId } = JSON.parse(String(init.body))
    if (drainAt.has(safeTx.nonce)) await setFunds(0n)
    const data = execCalldata(fromService(safeTx), signatures)
    const txHash = await client.sendTransaction({ chain: null, account, to: safe, data, gas: 10_000_000n })
    const receipt = await client.waitForTransactionReceipt({ hash: txHash })
    const [event] = parseEventLogs({ abi: SAFE_ABI, eventName: ['ExecutionSuccess', 'ExecutionFailure'], logs: receipt.logs })
    return Response.json({
      id: event.args.txHash, chainId, safe, nonce: safeTx.nonce, safeTx, status: 'included', currency: 'ETH',
      callSuccess: event.eventName === 'ExecutionSuccess', payment: String(event.args.payment), txHash,
    })
  })
  const quoteFor = async (intent: FlatIntent): Promise<FlatQuote> => {
    const quote = { url: RELAY, chain: local.chain, safe, registration, receiver, hash: zeroHash as Hex, safeTxGas: 100_000n, baseGas: 40_000n, total: 140_000n }
    const t = withFlatRefund(intentTx(intent, safe), quote)
    quote.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, t.nonce],
    })
    return quote
  }
  const run = async (intent: FlatIntent, drain = false) => {
    if (drain) drainAt.add(String(intent.nonce))
    const quote = await quoteFor(intent)
    return flatPayment(env, local, intent, undefined, quote, undefined, registration)
  }
  await expect(run(pay(100n, 0n), true)).rejects.toThrow('did not report a successful payment')
  // in its block, failed: never done, nor in Activity before it is recorded
  const { confirmations } = FLAT_CHAIN_PARAMS[31337]
  const reset = () => { FLAT_CHAIN_PARAMS[31337].confirmations = confirmations }
  onTestFinished(reset)
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  await expect(resolveFlatPayment(env, local, (await pending())!.hash)).rejects.toThrow()
  const inBlock = (await pending())!
  expect(inBlock.included?.status).toBe('failed')
  expect(doneInBlock(inBlock)).toBe(false)
  expect(await donePayments(env.db, local.chain, safe)).toEqual([])
  reset()
  const failed = await resolveFlatPayment(env, local, (await pending())!.hash)
  expect(failed).toMatchObject({ status: 'failed', nonce: '0' })
  expect(failed).not.toHaveProperty('payment')
  expect(BigInt(failed.refund!)).toBeGreaterThan(0n)
  expect(await client.getBalance({ address: receiver })).toBe(BigInt(failed.refund!))
  expect(await tokens(to)).toBe(0n)
  await setFunds(FUNDS)
  const call = (nonce: bigint, data: Hex): FlatIntent => ({ kind: 'call', nonce, to: TST.address, value: 0n, data })
  await run(call(1n, transfer(to, 10n)))
  expect(await latest()).toMatchObject({ status: 'paid', nonce: '1', payment: { kind: 'call', to: TST.address } })
  expect(await tokens(to)).toBe(10n)
  await expect(run(call(2n, transfer(to, 10n)), true)).rejects.toThrow('did not report a successful payment')
  expect(await resolveFlatPayment(env, local, (await pending())!.hash)).toMatchObject({ status: 'failed', nonce: '2' })
  await setFunds(FUNDS)
  await run(pay(1n, 3n))
  expect(await latest()).toMatchObject({ status: 'paid', nonce: '3', payment: { kind: 'erc20', value: '1' } })
  expect(await tokens(to)).toBe(11n)
})

localTest('a token whose transfer returns false is refused before signing and never counts as paid', async () => {
  const { env, db, local, client, account, safe, to, tokens, pending, latest, signed } = await fixture()
  const deployed = await client.deployContract({ abi: FALSE_TOKEN_ABI, bytecode: FALSE_TOKEN_CODE, account, chain: null })
  const token = (await client.waitForTransactionReceipt({ hash: deployed })).contractAddress!
  const FLS: FlatToken = { address: getAddress(token), symbol: 'FLS', decimals: 6 }
  setFlatTokens(local.chain, [TST, FLS])
  await local.send(FLS.address, transfer(safe, FUNDS))
  const refuse = (on: boolean) => local.send(FLS.address, encodeFunctionData({ abi: FALSE_TOKEN_ABI, functionName: 'setRefuse', args: [on] }))
  const pay = (amount: bigint, nonce: bigint): FlatIntent => ({ kind: 'erc20', nonce, token: FLS, to, amount })
  await refuse(true)
  await expect(reviewTransfer(db, local, await readFlat(env, local), to, '0.0001', FLS)).rejects.toThrow('does not confirm')
  await expect(flatPayment(env, local, pay(100n, 0n))).rejects.toThrow('does not confirm')
  expect(await pending()).toBeUndefined()
  expect(await signed()).toBe(0)
  await refuse(false)
  // The token starts refusing after every check and the Safe's simulation.
  const flip = { ...local, send: (async (...args) => { await refuse(true); return local.send(...args) }) as Send }
  await expect(flatPayment(env, flip, pay(100n, 0n))).rejects.toThrow('no transfer')
  expect(await pending()).toBeUndefined()
  const outcome = await latest()
  expect(outcome).toMatchObject({ status: 'failed', nonce: '0' })
  expect(outcome).not.toHaveProperty('payment')
  await refuse(false)
  const lost = { ...local, send: (async (...args) => {
    await refuse(true)
    await local.send(...args)
    throw new Error('lost response')
  }) as Send }
  await expect(flatPayment(env, lost, pay(100n, 1n))).rejects.toThrow('lost response')
  expect(await resolveFlatPayment(env, local, (await pending())!.hash)).toMatchObject({ status: 'failed', nonce: '1' })
  expect(await tokens(to, FLS.address)).toBe(0n)
  expect(await tokens(safe, FLS.address)).toBe(FUNDS)
  expect(await signed()).toBe(2)
})

localTest('a D6 token payment keeps its assigned nonce and is cancelled with the second leaf', async () => {
  const { env, manager, local, to, tokens, pay, pending, latest }: Fixture = await fixture()
  const tree = (await enrollFlatTree(env, manager, local, await readFlat(env, local))).tree!
  await expect(flatPayment(env, local, pay(1n, 0n))).rejects.toThrow('D6')
  const refused = { ...local, send: (async () => { throw new Error('permanently refused') }) as Send }
  await expect(flatPayment(env, refused, pay(100n, 0n), undefined, undefined, tree)).rejects.toThrow('permanently refused')
  const { hash, intent } = (await pending())!
  expect(intent).toEqual(pay(100n, 0n))
  await cancelPendingFlat(env, local, hash, undefined, undefined, tree)
  expect(await latest()).toMatchObject({ status: 'cancelled', hash })
  expect((await all<UseRecord>(env.db, 'uses')).map(r => r.keyIndex)).toEqual([0, 1])
  expect(await tokens(to)).toBe(0n)
  await flatPayment(env, local, pay(100n, 1n), undefined, undefined, tree)
  expect(await tokens(to)).toBe(100n)
  expect((await all<UseRecord>(env.db, 'uses')).map(r => r.keyIndex)).toEqual([0, 1, 2])
})

import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Address, type Hex, encodeFunctionData, getAddress, parseAbi, toHex } from 'viem'
import { afterEach, expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { RpcFail } from '../src/lib/dapp-rpc'
import { type FlatAsk, type SiteTx, flatDapps } from '../src/lib/flat-dapps'
import { type Local, PAYMENT_SAVED, connectFlat, flatPayment, lastFlatOutcome, readFlat, readPendingFlat, resolveFlatPayment, resumeFlatPayment, setupFlat } from '../src/lib/flat-owner'
import { FLAT_READS, IGNORED_FIELDS, flatRead, parseSiteTx, siteIntent } from '../src/lib/flat-site-tx'
import { LOCAL_TEST_TOKEN as TST } from '../src/lib/flat-tokens'
import type { Core } from '../src/lib/keylog'
import { ERC20_ABI, safeTx } from '../src/lib/safe'
import { dropKey, keyOf, setKey } from '../src/lib/sealed'
import { directCore, freshDb, randAddress, VOTE_OP, wasm } from './flat-helpers'

const CHAIN = 31337
const safe = getAddress('0x0000000000000000000000000000000000001234')
const to = getAddress('0x00000000000000000000000000000000000000ab')
const transfer = (recipient: Address, amount: bigint) => encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [recipient, amount] })
const approve = (spender: Address, amount: bigint) => encodeFunctionData({ abi: ERC20_ABI, functionName: 'approve', args: [spender, amount] })
const parse = (tx: unknown) => parseSiteTx(safe, CHAIN, [tx])
const code = (f: () => unknown) => {
  try {
    f()
  } catch (e) {
    return e instanceof RpcFail ? e.code : (e as Error).message
  }
  return 'no error'
}

afterEach(() => {
  vi.unstubAllGlobals()
  vi.unstubAllEnvs()
})

it('takes one transaction from the connected Safe to an address, on this chain', () => {
  expect(parse({ from: safe, to })).toEqual({ to, value: 0n, data: '0x', ignored: [] })
  expect(parse({ from: safe.toLowerCase(), to: to.toLowerCase(), value: '0x10', data: '0xABCD', chainId: '0x7a69' }))
    .toEqual({ to, value: 16n, data: '0xabcd', ignored: [] })
  expect(parse({ from: safe, to, chainId: CHAIN, value: 5 })).toMatchObject({ value: 5n })
  // from: required, and the connected Safe
  for (const from of [undefined, randAddress(), '0x1234', 7]) expect(code(() => parse({ from, to }))).toBe(-32602)
  // chainId: this chain only, as a quantity
  for (const chainId of ['0x1', 1, '31337', '0x', -1]) expect(code(() => parse({ from: safe, to, chainId }))).toBe(-32602)
  // to: required, no contract creation
  for (const missing of [undefined, null, '']) expect(code(() => parse({ from: safe, to: missing, data: '0x6080' }))).toBe(4200)
  expect(code(() => parse({ from: safe, to: '0x12' }))).toBe(-32602)
  // value and data: hex, data and input agree
  for (const value of ['10', '0x', 1.5, -1, '0x' + '1'.repeat(65)]) expect(code(() => parse({ from: safe, to, value }))).toBe(-32602)
  for (const data of ['abcd', '0xabc', '0xzz', 12]) expect(code(() => parse({ from: safe, to, data }))).toBe(-32602)
  expect(parse({ from: safe, to, input: '0x1234' }).data).toBe('0x1234')
  expect(parse({ from: safe, to, input: '0x1234', data: '0x1234' }).data).toBe('0x1234')
  expect(code(() => parse({ from: safe, to, input: '0x1234', data: '0x12' }))).toBe(-32602)
  // exactly one transaction object
  for (const params of [[], [{ from: safe, to }, {}], [null], [[]], 'x', { from: safe, to }])
    expect(code(() => parseSiteTx(safe, CHAIN, params))).toBe(-32602)
})

it('ignores the site’s gas, fee and nonce fields and refuses any other field', () => {
  const sent = Object.fromEntries(IGNORED_FIELDS.map(f => [f, f === 'accessList' ? [] : '0x7']))
  const call = parse({ from: safe, to, ...sent })
  expect(call).toEqual({ to, value: 0n, data: '0x', ignored: [...IGNORED_FIELDS] })
  expect(parse({ from: safe, to, nonce: '0x9', gas: undefined }).ignored).toEqual(['nonce'])
  for (const field of ['authorizationList', 'blobs', 'blobVersionedHashes', 'maxFeePerBlobGas', 'operation', 'safeTxGas'])
    expect(code(() => parse({ from: safe, to, [field]: [] }))).toBe(-32602)
})

it('makes exactly transfer(address,uint256) on a listed token with value 0 a token payment, anything else a call', () => {
  const nonce = 4n
  const intent = (call: { to: Address; value?: bigint; data: Hex }, chain = CHAIN) => siteIntent(chain, safe, { value: 0n, ...call }, nonce)
  expect(intent({ to: TST.address, data: transfer(to, 7n) })).toEqual({ kind: 'erc20', nonce, token: TST, to, amount: 7n })
  expect(intent({ to: TST.address, data: transfer(to, 7n).toUpperCase().replace('0X', '0x') as Hex })).toMatchObject({ kind: 'erc20' })
  const call = (c: { to: Address; value?: bigint; data: Hex }) => ({ kind: 'call', nonce, to: c.to, value: c.value ?? 0n, data: c.data.toLowerCase() })
  for (const c of [
    { to: TST.address, data: approve(to, 7n) },
    { to: TST.address, value: 1n, data: transfer(to, 7n) },
    { to: randAddress(), data: transfer(to, 7n) },
    { to: TST.address, data: (transfer(to, 7n) + '00') as Hex },
    { to: TST.address, data: ('0xa9059cbb' + 'ff'.repeat(12) + to.slice(2).toLowerCase() + toHex(7n, { size: 32 }).slice(2)) as Hex },
  ]) expect(intent(c)).toEqual(call(c))
  // Not listed on another chain.
  expect(intent({ to: TST.address, data: transfer(to, 7n) }, 1)).toMatchObject({ kind: 'call' })
})

it('passes only the listed reads to the local RPC, with the RPC’s own answer or error', async () => {
  expect([...FLAT_READS].sort()).toEqual([
    'eth_blockNumber', 'eth_call', 'eth_chainId', 'eth_estimateGas', 'eth_feeHistory', 'eth_gasPrice', 'eth_getBalance',
    'eth_getBlockByHash', 'eth_getBlockByNumber', 'eth_getCode', 'eth_getLogs', 'eth_getStorageAt', 'eth_getTransactionByHash',
    'eth_getTransactionCount', 'eth_getTransactionReceipt', 'eth_maxPriorityFeePerGas', 'net_version',
  ])
  const sent: unknown[] = []
  let answer: unknown = { jsonrpc: '2.0', id: 1, result: '0x5' }
  vi.stubGlobal('fetch', vi.fn(async (_url: string, init: RequestInit) => {
    sent.push(JSON.parse(String(init.body)))
    if (answer instanceof Error) throw answer
    return Response.json(answer)
  }))
  for (const method of ['eth_sendTransaction', 'eth_sendRawTransaction', 'eth_sign', 'eth_signTransaction', 'personal_sign',
    'eth_signTypedData_v4', 'wallet_sendCalls', 'wallet_switchEthereumChain', 'wallet_addEthereumChain', 'eth_accounts',
    'eth_requestAccounts', 'eth_getUncleByBlockHashAndIndex', 'eth_getProof', 'eth_newFilter', 'eth_subscribe', 'eth_simulateV1',
    'anvil_setBalance', 'debug_traceCall'])
    await expect(flatRead('http://127.0.0.1:1', method, [])).rejects.toMatchObject({ code: 4200 })
  expect(sent).toEqual([])
  expect(await flatRead('http://127.0.0.1:1', 'eth_blockNumber', undefined)).toBe('0x5')
  expect(sent).toEqual([{ jsonrpc: '2.0', id: 1, method: 'eth_blockNumber', params: [] }])
  await expect(flatRead('http://127.0.0.1:1', 'eth_call', {})).rejects.toMatchObject({ code: -32602 })
  answer = { jsonrpc: '2.0', id: 1, error: { code: 3, message: 'execution reverted', data: '0x08c379a0' } }
  await expect(flatRead('http://127.0.0.1:1', 'eth_call', [{ to }, 'latest'])).rejects.toMatchObject({ code: 3, message: 'execution reverted', data: '0x08c379a0' })
  answer = new TypeError('fetch failed to http://127.0.0.1:1')
  await expect(flatRead('http://127.0.0.1:1', 'eth_call', [{ to }, 'latest'])).rejects.toMatchObject({ code: -32603, message: 'The local RPC did not answer.' })
})

// --- Anvil ---

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
const FUNDS = 1_000_000n

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('sends a site’s token payment and call after review, and refuses others before signing', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client } = await startFlatLocal()
  try {
    const local = await connectFlat(url)
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
    const { db } = await freshDb()
    const env = { db, core: directCore() }
    const wallet = await setupFlat(env, manager, local)
    const { safe, owner } = wallet
    await local.send(TST.address, transfer(safe, FUNDS))
    const tokens = (holder: Address) => client.readContract({ address: TST.address, abi: ERC20_ABI, functionName: 'balanceOf', args: [holder] })
    let ask: FlatAsk | undefined
    let settled = 0
    const listen = (via: Local) => flatDapps(env, via, wallet, request => { ask = request }, () => { settled++ })
    let site = listen(local)
    const send = (method: string, params: unknown[] = []) => site.answer('https://local.example', 7, method, params)
    const until = async (done: () => boolean) => {
      for (let i = 0; i < 400 && !done(); i++) await new Promise(r => setTimeout(r, 25))
      expect(done()).toBe(true)
    }
    const reviewed = async () => {
      await until(() => !!ask?.refused || (!!ask?.tx && ask.tx !== 'checking'))
      return ask!
    }
    const tx = (fields: object) => send('eth_sendTransaction', [{ from: safe, ...fields }])

    // Unconnected: nothing but the chain; unsupported methods are 4200 either way.
    await expect(tx({ to })).rejects.toMatchObject({ code: 4100 })
    await expect(send('eth_blockNumber')).rejects.toMatchObject({ code: 4100 })
    await expect(send('wallet_sendCalls', [{ calls: [{ to }] }])).rejects.toMatchObject({ code: 4200 })
    const join = send('eth_requestAccounts')
    await ask!.approve()
    expect(await join).toEqual([safe])

    // Reads go to the local chain; signing and wallet methods never do.
    expect(BigInt(await send('eth_blockNumber') as string)).toBe(await client.getBlockNumber())
    expect(BigInt(await send('eth_getBalance', [safe, 'latest']) as string)).toBe(0n)
    // The latest block and fee reads that site libraries make for their fee estimates.
    const latest = await send('eth_getBlockByNumber', ['latest', false]) as { hash: Hex; number: Hex; transactions: unknown[] }
    expect(BigInt(latest.number)).toBe(await client.getBlockNumber())
    expect(await send('eth_getBlockByHash', [latest.hash, false])).toMatchObject({ hash: latest.hash, number: latest.number })
    expect(await send('eth_maxPriorityFeePerGas')).toMatch(/^0x[0-9a-f]+$/)
    for (const method of ['wallet_sendCalls', 'eth_sign', 'eth_signTransaction', 'eth_sendRawTransaction', 'wallet_switchEthereumChain', 'eth_getProof'])
      await expect(send(method, [])).rejects.toMatchObject({ code: 4200 })

    // Refused before any review: the fields, the chain and contract creation.
    await expect(send('eth_sendTransaction', [{ from: owner, to }])).rejects.toMatchObject({ code: -32602 })
    await expect(tx({ to, chainId: '0x1' })).rejects.toMatchObject({ code: -32602 })
    await expect(tx({ data: '0x6080' })).rejects.toMatchObject({ code: 4200 })
    expect(ask).toBeUndefined()

    // Refused by the wallet's checks: a call to the Safe's owner, and a token payment the Safe can't make.
    const toOwner = tx({ to: owner, data: '0x12345678' })
    await expect(toOwner).rejects.toMatchObject({ code: -32602, message: expect.stringContaining('owner') })
    expect((await reviewed()).refused).toContain('owner')
    const tooMuch = tx({ to: TST.address, data: transfer(to, FUNDS + 1n) })
    await expect(tooMuch).rejects.toMatchObject({ code: -32003, message: expect.stringContaining('TST balance') })
    ask!.reject()
    expect(ask).toBeUndefined()

    // A token payment, reviewed as one; the site's gas and nonce are ignored.
    const paying = tx({ to: TST.address, data: transfer(to, 250_000n), gas: '0x5208', nonce: '0x9' })
    // One review at a time.
    await expect(tx({ to: TST.address, data: approve(to, 1n) })).rejects.toMatchObject({ code: -32005 })
    const payment = await reviewed()
    const review = payment.tx as SiteTx
    expect(review.review.intent).toEqual({ kind: 'erc20', nonce: 0n, token: TST, to, amount: 250_000n })
    expect(review.ignored).toEqual(['gas', 'nonce'])
    expect(review.tx.nonce).toBe(0n)
    await Promise.all([payment.approve(), payment.approve()])
    const hash = await paying as Hex
    const receipt = await client.getTransactionReceipt({ hash })
    expect(receipt.status).toBe('success')
    expect(await tokens(to)).toBe(250_000n)
    expect(await lastFlatOutcome(db, CHAIN, safe)).toMatchObject({ status: 'paid', transaction: hash, payment: { kind: 'erc20', to } })
    expect(settled).toBe(1)
    expect(ask).toBeUndefined()

    // A contract call: TST's approve.
    const spender = randAddress()
    const calling = tx({ to: TST.address, data: approve(spender, 5n), value: '0x0' })
    const call = await reviewed()
    expect((call.tx as SiteTx).review.intent).toMatchObject({ kind: 'call', nonce: 1n, to: TST.address, value: 0n })
    await call.approve()
    expect((await client.getTransactionReceipt({ hash: await calling as Hex })).status).toBe('success')
    expect(await client.readContract({
      address: TST.address, abi: parseAbi(['function allowance(address, address) view returns (uint256)']), functionName: 'allowance', args: [safe, spender],
    })).toBe(5n)

    // The member rejects one: nothing is signed.
    const no = tx({ to: TST.address, data: approve(spender, 9n) })
    const rejected = await reviewed()
    rejected.reject()
    await expect(no).rejects.toMatchObject({ code: 4001 })

    // A signed transaction whose delivery was lost: the site hears that it is pending in the wallet,
    // and further transactions are refused until it is resolved there.
    site.close()
    site = listen({ ...local, send: (async () => { throw new Error('lost before delivery') }) as Local['send'] })
    const rejoin = send('eth_requestAccounts')
    await ask!.approve()
    await rejoin
    const lost = tx({ to: TST.address, data: transfer(to, 1n), value: '0x0' })
    const signed = await reviewed()
    await expect(signed.approve()).rejects.toThrow('lost before delivery')
    await expect(lost).rejects.toMatchObject({ code: -32000, message: expect.stringContaining('pending') })
    const held = await readPendingFlat(env, local)
    expect(held).toMatchObject({ nonce: 2n, intent: { kind: 'erc20', amount: 1n } })
    await expect(tx({ to: TST.address, data: approve(spender, 1n) })).rejects.toMatchObject({ code: -32002 })
    expect(await readPendingFlat(env, local)).toEqual(held)
    // The page stays connected while it is pending.
    expect(await send('eth_chainId')).toBe('0x7a69')
    await resumeFlatPayment(env, local, undefined, held!.hash)
    expect(await tokens(to)).toBe(250_001n)
    expect(await readPendingFlat(env, local)).toBeUndefined()
    site.close()
    await expect(send('eth_accounts')).rejects.toMatchObject({ code: 4900 })
  } finally {
    proc.kill()
  }
}, 120_000)

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('the wallet locks once a payment is saved: the site hears it is pending, and nothing says it wasn’t signed', async () => {
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  const { proc, url, client } = await startFlatLocal()
  try {
    const local = await connectFlat(url)
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
    const { db } = await freshDb()
    const env = { db, core: directCore() }
    const wallet = await setupFlat(env, manager, local)
    const { safe } = wallet
    await local.send(TST.address, transfer(safe, FUNDS))
    await local.send(safe, '0x', 1_000n)
    const tokens = (holder: Address) => client.readContract({ address: TST.address, abi: ERC20_ABI, functionName: 'balanceOf', args: [holder] })
    const key = keyOf(db)!
    // "Lock now", or the auto-lock, while the payment is delivered: it is on chain by then
    const locking = { ...local, send: (async (...a: Parameters<Local['send']>) => { const sent = await local.send(...a); dropKey(db); return sent }) as Local['send'] }
    let ask: FlatAsk | undefined
    const site = flatDapps(env, locking, wallet, request => { ask = request })
    const send = (method: string, params: unknown[] = []) => site.answer('https://local.example', 7, method, params)
    const join = send('eth_requestAccounts')
    await ask!.approve()
    await join
    /** The site's token payment approved, `step` run on each of its steps; what the panel says. */
    const pay = async (amount: bigint, step?: (label: string) => void) => {
      const heard = send('eth_sendTransaction', [{ from: safe, to: TST.address, data: transfer(to, amount) }]).catch(e => site.error(e))
      await vi.waitFor(() => expect(ask?.tx && ask.tx !== 'checking').toBe(true), 10_000)
      const told = await ask!.approve(step).then(() => '', e => (e as Error).message)
      return { heard: await heard, told }
    }
    const pending = { code: -32000, message: expect.stringContaining('outcome is pending') }

    const paid = await pay(7n)
    expect(await tokens(to)).toBe(7n)
    expect(paid.heard).toEqual(pending)
    expect(paid.told).toMatch(/signed payment/)
    expect(paid.told).not.toMatch(/nothing was signed/i)
    // Reading or checking the payment while locked doesn't say so either.
    for (const read of [readPendingFlat(env, local), resumeFlatPayment(env, local), resolveFlatPayment(env, local, '0x')]) {
      const e = await read.then(() => '', e => (e as Error).message)
      expect(e).toMatch(/locked/)
      expect(e).not.toMatch(/nothing was signed/i)
    }
    setKey(db, key)
    const saved = (await readPendingFlat(env, local))!
    expect(await resolveFlatPayment(env, local, saved.hash)).toMatchObject({ status: 'paid' })

    // Locked right at the save, before anything is sent.
    const early = await pay(9n, label => { if (label === PAYMENT_SAVED) dropKey(db) })
    expect(early.heard).toEqual(pending)
    expect(early.told).not.toMatch(/nothing was signed/i)
    expect(await tokens(to)).toBe(7n)
    setKey(db, key)
    const held = (await readPendingFlat(env, local))!
    expect(held).toMatchObject({ nonce: 1n })
    await resumeFlatPayment(env, local, undefined, held.hash)
    expect(await tokens(to)).toBe(16n)

    // The wallet's own Send.
    const current = await readFlat(env, local)
    const own = await flatPayment(env, locking, safeTx({ to: randAddress(), value: 5n, nonce: current.nonce }), undefined, undefined, undefined, current)
      .then(() => '', e => (e as Error).message)
    expect(own).toMatch(/signed payment/)
    expect(own).not.toMatch(/nothing was signed/i)
    setKey(db, key)

    // A message signed as the wallet locks: the site gets no signature, and the panel says that.
    const core = env.core
    env.core = { call: (async (...a: Parameters<Core['call']>) => { const r = await core.call(...a); if (a[0] === VOTE_OP) dropKey(db); return r }) as Core['call'] }
    const heard = send('personal_sign', [toHex('hello'), safe]).then(r => ({ result: r }), e => site.error(e))
    const told = await ask!.approve().then(() => '', e => (e as Error).message)
    expect(await heard).toMatchObject({ code: 4900 })
    expect(told).toMatch(/did not get/)
    expect(told).not.toMatch(/nothing was signed/i)
    setKey(db, key)
  } finally {
    proc.kill()
  }
}, 120_000)

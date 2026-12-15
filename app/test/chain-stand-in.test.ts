// The stand-ins themselves (chain-stand-in.ts, queue-stand-in.ts), read back through the app's own
// readers: what they hold must be what the app reads from a node and the queues, or the flows'
// tests (admin-flows.test.ts) would test against something else.

import { type Address, type Hex, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi, parseAbi, parseEther, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { readAdminTree, readOwner } from '../src/lib/admin-chain'
import { ctxFor, isOwnerContract, safeState } from '../src/lib/chain'
import { putSetting } from '../src/lib/db'
import { safeTxHash } from '../src/lib/flows'
import { recordThenSign } from '../src/lib/keylog'
import { MULTICALL3 } from '../src/lib/chains'
import { readSafeSettings } from '../src/lib/safe-settings'
import { SAFE_ABI, cancelTx, encodeForCore, safeTx, toService } from '../src/lib/safe'
import { scanSince } from '../src/lib/scan'
import { Service, ServiceError } from '../src/lib/service'
import { factoryProblem } from '../src/lib/solo'
import { ChainStandIn, revert, safeTxHashOf, stubNetwork } from './chain-stand-in'
import { deviceWithTree, directCore, freshDb, randAddress } from './helpers'
import { QueueStandIn, RELAYER_LIMITS } from './queue-stand-in'

afterEach(() => vi.unstubAllGlobals())

const core = directCore()
const ERC20 = parseAbi(['function symbol() view returns (string)', 'function balanceOf(address owner) view returns (uint256)'])

describe('the chain stand-in', () => {
  it('an AdminOwner’s words, as the app reads them: its admin key, counter, slots and tree; its code the proxy the app recognizes', async () => {
    const chain = new ChainStandIn({ core })
    const owner = randAddress()
    const safe = randAddress()
    const admin = { verifier: randAddress(), key: toHex(new Uint8Array(32).fill(1)) }
    const slot3 = { verifier: randAddress(), key: toHex(new Uint8Array(32).fill(3)), setting: 7 }
    const root = toHex(new Uint8Array(24).fill(0xab))
    chain.addAdminOwner({ address: owner, admin, counter: 9, slots: { 3: slot3 }, trees: [{ safe, slot: 3, root, setting: 7, start: 12, height: 6 }] })
    const ctx = chain.ctx()
    const st = await readOwner(ctx, core, owner)
    // the app keeps the words' hex as the core gives it: lower case
    const l = (h: string) => h.toLowerCase()
    expect(st).toEqual({ exists: true, admin: { verifier: l(admin.verifier), key: admin.key }, counter: 9, slots: [null, null, null, { key: { verifier: l(slot3.verifier), key: slot3.key }, setting: 7 }] })
    expect(await readAdminTree(ctx, core, owner, safe, 3)).toEqual({ root, setting: 7, start: 12, height: 6 })
    expect(await readAdminTree(ctx, core, owner, safe, 1)).toBeNull()
    expect(await isOwnerContract(ctx, core, owner)).toBe(true)
    expect(await readOwner(ctx, core, randAddress())).toMatchObject({ exists: false })
  })

  it('a Safe through the app’s own client (ctxFor, by fetch): its state, its settings, the hash it computes, the factory', async () => {
    const chain = new ChainStandIn()
    const modules = [randAddress(), randAddress()]
    const guard = randAddress()
    const s = chain.addSafe({ owners: [randAddress(), randAddress()], threshold: 2, nonce: 3, modules, guard })
    stubNetwork(chain)
    const { db } = await freshDb()
    await putSetting(db, `rpc:${chain.id}`, chain.rpcUrl)
    const ctx = await ctxFor(db, chain.id)
    expect(await safeState(ctx, s.address)).toEqual({ nonce: 3, threshold: 2, owners: s.owners, version: '1.4.1' })
    expect(await readSafeSettings(ctx, s.address)).toMatchObject({ modules, moreModules: false, guard, moduleGuard: null, fallbackHandler: s.fallbackHandler })
    // EIP-712 here, the core's hash in the app: the same
    const tx = safeTx({ to: randAddress(), value: 5n, data: '0x1234', nonce: 3n, gasPrice: 1n, baseGas: 7n, refundReceiver: randAddress() })
    const args = [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, tx.nonce] as const
    expect(await ctx.client.readContract({ address: s.address, abi: SAFE_ABI, functionName: 'getTransactionHash', args })).toBe(await safeTxHash(core, chain.id, s.address, tx))
    expect(await factoryProblem(ctx)).toBeNull()
  })

  it('blocks: a read at an earlier block sees the state then; one past the head is refused', async () => {
    const chain = new ChainStandIn({ head: 50n })
    const s = chain.addSafe({ owners: [randAddress()], nonce: 1 })
    const ctx = chain.ctx()
    chain.mine()
    s.nonce = 2
    expect(chain.head).toBe(51n)
    expect((await safeState(ctx, s.address, 50n)).nonce).toBe(1)
    expect((await safeState(ctx, s.address)).nonce).toBe(2)
    await expect(safeState(ctx, s.address, 52n)).rejects.toThrow(/header not found/)
    // a Safe added later isn't there at the earlier block
    const later = chain.addSafe({ owners: [randAddress()] })
    chain.mine()
    await expect(safeState(ctx, later.address, 50n)).rejects.toThrow(/There is no Safe at/)
    const b = await ctx.client.getBlock({ blockNumber: 51n })
    expect(b.timestamp - (await ctx.client.getBlock({ blockNumber: 50n })).timestamp).toBe(12n)
  })

  it('Multicall3: aggregate3’s calls at the block asked, one that fails and may not reverting the whole', async () => {
    const chain = new ChainStandIn({ head: 50n })
    const s = chain.addSafe({ owners: [randAddress()], balance: parseEther('1') })
    const ctx = chain.ctx()
    chain.mine()
    chain.setBalance(s.address, parseEther('2'))
    const eth = { target: MULTICALL3, allowFailure: false, callData: encodeFunctionData({ abi: multicall3Abi, functionName: 'getEthBalance', args: [s.address] }) }
    const bad = (allowFailure: boolean) => ({ target: s.address, allowFailure, callData: '0xdeadbeef' as Hex })
    const aggregate3 = (calls: (typeof eth)[], blockNumber?: bigint) => ctx.client.readContract({ address: MULTICALL3, abi: multicall3Abi, functionName: 'aggregate3', args: [calls], blockNumber })
    expect(await aggregate3([eth, bad(true)], 50n)).toEqual([
      { success: true, returnData: toHex(parseEther('1'), { size: 32 }) },
      { success: false, returnData: '0x' },
    ])
    expect((await aggregate3([eth]))[0].returnData).toBe(toHex(parseEther('2'), { size: 32 }))
    await expect(aggregate3([eth, bad(false)])).rejects.toThrow(/revert/)
    // none where the canonical contracts aren't put
    await expect(new ChainStandIn({ canonical: false }).ctx().client.readContract({ address: MULTICALL3, abi: multicall3Abi, functionName: 'aggregate3', args: [[eth]] })).rejects.toThrow(/returned no data/)
  })

  it('aggregate3’s calls carry state from one to the next, as the EVM does: a later call reads what an earlier one moved; nothing outlives the eth_call (#195)', async () => {
    const chain = new ChainStandIn({ head: 50n })
    const [usdc, hostile, safe, other] = [randAddress(), randAddress(), randAddress(), randAddress()]
    chain.addToken(usdc, { symbol: 'USDC', decimals: 6, balances: { [safe]: 5n, [hostile]: 1_000_000n } })
    // a token whose balanceOf moves all the USDC it holds to whom it is asked about, then says 0;
    // its symbol() moves some and reverts: a call that reverts changes nothing
    chain.setContract(hostile, (data, _from, _chain, frame = chain.frame()) => {
      if (data === encodeFunctionData({ abi: ERC20, functionName: 'symbol' })) {
        frame.move(usdc, hostile, other, 1n)
        throw revert()
      }
      const who = decodeFunctionData({ abi: ERC20, data }).args![0] as Address
      frame.move(usdc, hostile, who, frame.balanceOf(usdc, hostile))
      return encodeFunctionResult({ abi: ERC20, functionName: 'balanceOf', result: 0n })
    })
    const ctx = chain.ctx()
    const call = (target: Address, data: Hex) => ({ target, allowFailure: true, callData: data })
    const balance = (who: Address) => encodeFunctionData({ abi: ERC20, functionName: 'balanceOf', args: [who] })
    const symbol = encodeFunctionData({ abi: ERC20, functionName: 'symbol' })
    const aggregate3 = (calls: ReturnType<typeof call>[]) => ctx.client.readContract({ address: MULTICALL3, abi: multicall3Abi, functionName: 'aggregate3', args: [calls] })
    const amounts = (r: readonly { success: boolean; returnData: Hex }[]) => r.map((x) => (x.success ? BigInt(x.returnData) : null))
    // the USDC read before the hostile token: 5; after it, in the same call: 1,000,005
    expect(amounts(await aggregate3([call(usdc, balance(safe)), call(hostile, symbol), call(hostile, balance(safe)), call(usdc, balance(safe)), call(usdc, balance(other))]))).toEqual([5n, null, 0n, 1_000_005n, 0n])
    // the supply stays what it was: the USDC moved, none made
    const supply = encodeFunctionData({ abi: parseAbi(['function totalSupply() view returns (uint256)']), functionName: 'totalSupply' })
    expect(amounts(await aggregate3([call(hostile, balance(safe)), call(usdc, supply)]))).toEqual([0n, 1_000_005n])
    // a call of its own after it, and a read of the token alone: as the block has it
    expect(amounts(await aggregate3([call(usdc, balance(safe))]))).toEqual([5n])
    expect(await ctx.client.readContract({ address: usdc, abi: ERC20, functionName: 'balanceOf', args: [safe] })).toBe(5n)
    // per block, as the rest of the state
    chain.mine()
    chain.setTokenBalance(usdc, safe, 7n)
    expect(await ctx.client.readContract({ address: usdc, abi: ERC20, functionName: 'balanceOf', args: [safe], blockNumber: 50n })).toBe(5n)
    expect(await ctx.client.readContract({ address: usdc, abi: ERC20, functionName: 'balanceOf', args: [safe] })).toBe(7n)
    expect(await ctx.client.readContract({ address: usdc, abi: ERC20, functionName: 'symbol' })).toBe('USDC')
  })

  it('the signer’s signature check: a signature of its tree for its hash only, while the slot’s setting is the tree’s', async () => {
    const { db } = await freshDb()
    const { device, tree } = await deviceWithTree(db, core)
    const chain = new ChainStandIn({ core })
    const o = chain.addAdminOwner({
      address: getAddress(device.owner),
      counter: 3,
      slots: { 2: { verifier: randAddress(), key: device.publicKey, setting: 3 } },
      trees: [{ safe: getAddress(tree.safe), slot: 2, root: tree.root, setting: 3, start: tree.start, height: tree.height }],
    })
    const t = safeTx({ to: randAddress(), value: 1n, nonce: 5n })
    const h = await safeTxHash(core, chain.id, getAddress(tree.safe), t)
    const s = await recordThenSign(db, core, device, tree, encodeForCore(t), 5, h)
    const data = toHex(s.data)
    expect(await chain.accepts(o, h, data)).toBe(true)
    expect(await chain.accepts(o, toHex(new Uint8Array(32).fill(1)), data)).toBe(false)
    o.slots[2]!.setting = 4
    expect(await chain.accepts(o, h, data)).toBe(false)
  })

  it('an execution: the nonce used in a new block, ExecutionSuccess logged, its input with the signatures, as the app’s scan reads them', async () => {
    const { db } = await freshDb()
    const { tree } = await deviceWithTree(db, core, 5)
    const chain = new ChainStandIn()
    const s = chain.addSafe({ address: getAddress(tree.safe), owners: [randAddress()], nonce: 5 })
    const sigs = `0x${'22'.repeat(65)}` as Hex
    const txHash = chain.execute(s.address, safeTx({ to: randAddress(), nonce: 5n }), sigs)
    expect([s.nonce, chain.head]).toEqual([6, 101n])
    const sc = await scanSince(chain.ctx(), db, tree, s.address, chain.head, 6)
    expect(sc).toMatchObject({ complete: true, executions: [{ txHash, block: 101n, signatures: sigs }] })
  })

  it('faults: a method that fails, and an answer in place of the stand-in’s', async () => {
    const chain = new ChainStandIn()
    const a = randAddress()
    chain.setCode(a, '0x6000')
    const ctx = chain.ctx()
    const undo = chain.fail('eth_getCode', 'the endpoint is away')
    await expect(ctx.client.getCode({ address: a })).rejects.toThrow(/the endpoint is away/)
    undo()
    chain.intercept((m) => (m === 'eth_getCode' ? '0x60016001' : undefined))
    expect(await ctx.client.getCode({ address: a })).toBe('0x60016001')
  })
})

describe('the queue stand-ins', () => {
  const alice = privateKeyToAccount(generatePrivateKey())
  const bob = privateKeyToAccount(generatePrivateKey())

  function setup(kind: 'relayer' | 'service') {
    const chain = new ChainStandIn()
    const s = chain.addSafe({ owners: [alice.address, bob.address], threshold: 2, nonce: 4 })
    const q = new QueueStandIn({ kind, base: 'https://queue.stand-in.test/api', chain })
    const propose = async (who: typeof alice, tx: ReturnType<typeof safeTx>, sender: Address = who.address, hash?: Hex) => {
      const h = hash ?? safeTxHashOf(chain.id, s.address, tx)
      return q.propose(s.address, { ...toService(tx), contractTransactionHash: h, sender, signature: await who.sign({ hash: safeTxHashOf(chain.id, s.address, tx) }) })
    }
    return { chain, s, q, propose }
  }

  it('the relayer’s: the hash of the fields, the sender, the signers, the nonce window and the limits at a nonce', async () => {
    const { s, q, propose } = setup('relayer')
    const t = (n: bigint, v = 1n) => safeTx({ to: randAddress(), value: v, nonce: n })
    expect((await propose(alice, t(4n), alice.address, `0x${'00'.repeat(32)}`)).status).toBe(422)
    expect((await propose(alice, t(4n), bob.address)).status).toBe(422)
    expect((await propose(privateKeyToAccount(generatePrivateKey()), t(4n))).status).toBe(422)
    expect((await propose(alice, t(3n))).status).toBe(422)
    expect((await propose(alice, t(4n + BigInt(RELAYER_LIMITS.ahead!) + 1n))).status).toBe(422)
    // two of one proposer, five at the nonce, a cancel apart
    expect((await propose(alice, t(4n, 1n))).status).toBe(201)
    expect((await propose(alice, t(4n, 2n))).status).toBe(201)
    expect((await propose(alice, t(4n, 3n))).status).toBe(409)
    expect((await propose(bob, t(4n, 4n))).status).toBe(201)
    expect((await propose(bob, t(4n, 5n))).status).toBe(201)
    q.put({ ...q.atNonce(s.address, 4)[0], safeTxHash: `0x${'11'.repeat(32)}`, proposer: randAddress() })
    const full = await propose(bob, t(4n, 6n))
    expect([full.status, JSON.stringify(full.body)]).toEqual([409, expect.stringMatching(/as many as it keeps \(queuePerNonce\); a cancel still has room/)])
    expect((await propose(bob, cancelTx(s.address, 4n))).status).toBe(201)
    expect((await propose(bob, { ...cancelTx(s.address, 4n), gasPrice: 1n })).status).toBe(409)
    // a confirmation of what it holds, and of what it doesn't
    const [first] = q.atNonce(s.address, 4)
    expect((await q.confirm(first.safeTxHash, { signature: await bob.sign({ hash: first.safeTxHash }) })).status).toBe(201)
    expect(q.get(first.safeTxHash)!.confirmations).toHaveLength(2)
    expect((await q.confirm(`0x${'22'.repeat(32)}`, { signature: await bob.sign({ hash: first.safeTxHash }) })).status).toBe(404)
  })

  it('Safe’s service: a signer’s first confirmation kept, a later one dropped', async () => {
    const { chain, s, q, propose } = setup('service')
    const tx = safeTx({ to: randAddress(), value: 1n, nonce: 4n })
    const h = safeTxHashOf(chain.id, s.address, tx)
    expect((await propose(alice, tx)).status).toBe(201)
    const first = q.get(h)!.confirmations![0].signature
    // another signature of alice's over the same hash (eth_sign's form)
    const other = await alice.signMessage({ message: { raw: h } })
    const v = Number.parseInt(other.slice(-2), 16) + 4
    expect((await q.confirm(h, { signature: `${other.slice(0, -2)}${v.toString(16)}` as Hex })).status).toBe(201)
    expect(q.get(h)!.confirmations!.map((c) => c.signature)).toEqual([first])
  })

  it('reads as the app’s client asks them, a page at a time; a queue that lies, fails or is away', async () => {
    const { chain, s, q, propose } = setup('relayer')
    q.limits = { ...RELAYER_LIMITS, perNonce: 500, perOwnerPerNonce: 500 }
    for (let i = 0; i < 150; i++) await propose(i % 2 ? alice : bob, safeTx({ to: randAddress(), value: BigInt(i), nonce: 4n + BigInt(i % 3) }))
    stubNetwork(chain, q)
    const read = new Service(q.base)
    expect(await read.pending(s.address, 4)).toHaveLength(150)
    expect(await read.atNonce(s.address, 5)).toHaveLength(50)
    expect(q.reads.filter((r) => r.includes('offset='))).toHaveLength(1)
    q.rewrite = (t) => ({ ...t, value: '0' })
    expect((await read.atNonce(s.address, 6)).every((t) => t.value === '0')).toBe(true)
    q.failReads = 503
    await expect(read.atNonce(s.address, 6)).rejects.toThrow(ServiceError)
    q.down = true
    await expect(read.atNonce(s.address, 6)).rejects.toThrow(/didn’t answer \(fetch failed\)/)
  })
})

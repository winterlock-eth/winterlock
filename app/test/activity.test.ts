// A Safe's activity from Safe's Transaction Service (lib/activity.ts), against the service's
// stand-in (queue-stand-in.ts): what each kind of entry becomes, the pages, the switch in Settings,
// the service failing or asking to wait, and what is left out; what else moved in the Safe's own
// transactions; a token's details from the chain where the service gives none, read once a
// session; and the name over the other party; a swap read from the transfers alone; what waits in
// the queues, To sign and Waiting. On the screen (screens/activity.tsx), the sign before an amount
// and what a screen reader hears, and the amounts kept to one line: at the row's size, a step
// smaller, then in compact notation, in the rooms the row's grid leaves; the second line's end, the
// time or the dollar value, by this browser's setting.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, createPublicClient, custom, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, keccak256, multicall3Abi, parseAbi, parseEther, parseUnits, toBytes, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type ActivityEntry, FILTER_MARKS, FILTER_MARK_KEY, ROW_ENDS, ROW_END_KEY, byDay, compactUnits, dayOf, filterMark, forgetTokenDetails, partyEnsNames, partyName, pendingEntries, pendingGroups, readActivity, rowEnd, swapOf } from '../src/lib/activity'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { putSetting } from '../src/lib/db'
import { ENS_RESOLVER, forgetNames } from '../src/lib/ens'
import { ownerChangeData } from '../src/lib/owner-calls'
import { batchTx, cancelTx, safeTx } from '../src/lib/safe'
import { PRICED } from '../src/lib/prices'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { Amount, type Fit, ROOM, Row, type Shown, SwapIn, amountText, fitAmounts, pastRow, titleOf, valueOf, waitingRow } from '../src/screens/activity'
import { type CallHandler, ChainStandIn, json, revert, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'
import { QueueStandIn, listing } from './queue-stand-in'

afterEach(() => vi.unstubAllGlobals())

const CHAIN = 11155111
const label = (s: string): Hex => keccak256(toBytes(`activity test: ${s}`))
const addr = (s: string): Address => getAddress(`0x${label(s).slice(26)}`)
const SAFE = addr('safe')
const BOB = addr('bob')
const CAROL = addr('carol')
const NEW_SIGNER = addr('new signer')
const USDC = addr('usdc')
const DAPP = addr('a site’s contract')
const ERC20 = parseAbi(['function transfer(address to, uint256 amount) returns (bool)', 'function approve(address spender, uint256 amount) returns (bool)'])
const SET = parseAbi(['function enableModule(address module)'])
/** a time on 10 Dec 2026, `h` hours on */
const at = (h: number) => new Date(Date.UTC(2026, 11, 10, h)).toISOString()

function service() {
  const s = new QueueStandIn({ kind: 'service', base: chainById(CHAIN).service! })
  const net = stubNetwork(s)
  return { s, asked: net.asked }
}

/** An executed transaction of the Safe's, at nonce `n`, as the service lists it. */
function executed(s: QueueStandIn, n: number, fields: { to: Address; value?: bigint; data?: Hex; operation?: 0 | 1 }, when: string, ok = true) {
  const tx = safeTx({ ...fields, nonce: BigInt(n) })
  s.put(listing(SAFE, tx, label(`safe tx ${n}`), { isExecuted: true, isSuccessful: ok, transactionHash: label(`chain tx ${n}`), executionDate: when }))
}

const shape = (e: ActivityEntry) => [e.kind, e.change ?? null, e.party, e.amount ? `${e.amount.value} ${e.amount.symbol}` : null, e.ok]
/** What else moved in an own transaction: each token's way, amount and symbol. */
const moves = (e: ActivityEntry) => e.moved?.map((m) => `${m.way} ${m.value} ${m.symbol}`)
const transfer = (to: Address, amount: bigint) => encodeFunctionData({ abi: ERC20, functionName: 'transfer', args: [to, amount] })
const READS = parseAbi(['function symbol() view returns (string)', 'function decimals() view returns (uint8)'])
/** A token's contract that answers its symbol and decimals. */
const token =
  (symbol: string, decimals: number): CallHandler =>
  (data) => {
    const { functionName } = decodeFunctionData({ abi: READS, data })
    return encodeFunctionResult({ abi: READS, functionName, result: functionName === 'symbol' ? symbol : decimals } as never)
  }

describe('activity', () => {
  it('lists what was sent and received, signer changes, calls, batches and the rest, newest first, each with its explorer link', async () => {
    const { db } = await freshDb()
    const { s } = service()
    s.token(USDC, 'USDC', 6)
    executed(s, 0, { to: SAFE, data: ownerChangeData([], { kind: 'add', owner: NEW_SIGNER, threshold: 2 }) }, at(1))
    executed(s, 1, { to: BOB, value: parseEther('0.25') }, at(2))
    executed(s, 2, { to: USDC, data: encodeFunctionData({ abi: ERC20, functionName: 'transfer', args: [CAROL, parseUnits('500', 6)] }) }, at(3))
    executed(s, 3, { to: DAPP, value: parseEther('0.01'), data: '0x12345678' }, at(4), false)
    executed(s, 4, batchTx([{ to: BOB, value: 1n, data: '0x' }, { to: CAROL, value: 2n, data: '0x' }], 5n), at(5))
    s.put(listing(SAFE, cancelTx(SAFE, 5n), label('safe tx 5'), { isExecuted: true, isSuccessful: true, transactionHash: label('chain tx 5'), executionDate: at(6) }))
    executed(s, 6, { to: SAFE, data: encodeFunctionData({ abi: SET, functionName: 'enableModule', args: [DAPP] }) }, at(7))
    executed(s, 7, { to: USDC, data: encodeFunctionData({ abi: ERC20, functionName: 'approve', args: [DAPP, 10n] }) }, at(8))
    s.receive(SAFE, { from: CAROL, value: parseEther('0.5'), hash: label('in 1'), at: at(9) })
    s.receive(SAFE, { from: BOB, value: parseUnits('100', 6), hash: label('in 2'), at: at(10), token: USDC })

    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map(shape)).toEqual([
      ['received', null, BOB, '100000000 USDC', true],
      ['received', null, CAROL, `${parseEther('0.5')} ETH`, true],
      ['call', null, USDC, null, true],
      ['other', 'settings', null, null, true],
      ['other', 'rejection', null, null, true],
      ['batch', null, null, null, true],
      ['call', null, DAPP, `${parseEther('0.01')} ETH`, false],
      ['sent', null, CAROL, '500000000 USDC', true],
      ['sent', null, BOB, `${parseEther('0.25')} ETH`, true],
      ['signers', 'add', NEW_SIGNER, null, true],
    ])
    expect(p.entries.find((e) => e.kind === 'batch')?.calls).toBe(2)
    expect(p.entries.find((e) => e.kind === 'sent' && e.amount?.symbol === 'USDC')?.amount).toEqual({ value: 500_000000n, decimals: 6, symbol: 'USDC', token: USDC })
    const last = p.entries[p.entries.length - 1]
    expect({ hash: last.hash, explorer: last.explorer, at: last.at, id: last.id }).toEqual({
      hash: label('chain tx 0'),
      explorer: `https://sepolia.etherscan.io/tx/${label('chain tx 0')}`,
      at: Date.parse(at(1)),
      id: label('safe tx 0'),
    })
    expect(p.next).toBeNull()
    // one request, for the checksummed address: the service refuses another
    expect(s.reads).toEqual([`/v2/safes/${SAFE}/all-transactions/?limit=20&offset=0&ordering=-timestamp`])
  })

  it('reads a page at a time: the next page from the service’s offset, none after the last', async () => {
    const { db } = await freshDb()
    const { s } = service()
    for (let i = 0; i < 25; i++) s.receive(SAFE, { from: BOB, value: BigInt(i + 1), hash: label(`in ${i}`), at: new Date(Date.UTC(2026, 11, 1, 0, i)).toISOString() })
    const first = await readActivity(db, CHAIN, SAFE)
    if (first.status !== 'ok') throw new Error(first.status)
    expect({ n: first.entries.length, next: first.next, newest: first.entries[0].amount?.value }).toEqual({ n: 20, next: 20, newest: 25n })
    const second = await readActivity(db, CHAIN, SAFE, first.next!)
    if (second.status !== 'ok') throw new Error(second.status)
    expect({ n: second.entries.length, next: second.next, oldest: second.entries[4].amount?.value }).toEqual({ n: 5, next: null, oldest: 1n })
    expect(s.reads[1]).toBe(`/v2/safes/${SAFE}/all-transactions/?limit=20&offset=20&ordering=-timestamp`)
  })

  it('an empty history is a page of nothing, with no next', async () => {
    const { db } = await freshDb()
    service()
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'ok', entries: [], next: null })
  })

  it('while the service is switched off, asks nothing and says so; on a chain it doesn’t serve, asks nothing', async () => {
    const { db } = await freshDb()
    const { s, asked } = service()
    s.receive(SAFE, { from: BOB, value: 1n, hash: label('in'), at: at(1) })
    await setServiceOn(db, SAFE_SERVICE_ID, false)
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'off' })
    await setServiceOn(db, SAFE_SERVICE_ID, true)
    expect(chainById(421614).service).toBeNull()
    expect(await readActivity(db, 421614, SAFE)).toEqual({ status: 'unserved' })
    expect(asked).toEqual([])
  })

  it('the service down, failing, asking to wait, or answering something else', async () => {
    const { db } = await freshDb()
    const { s } = service()
    s.down = true
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'down' })
    s.down = false
    s.failReads = 503
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'http', code: 503 })
    s.failReads = undefined
    s.intercept = () => json({ detail: 'Request was throttled.' }, 429, { 'Retry-After': '30' })
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'rate-limit', code: 429, retryAfter: 30 })
    s.intercept = () => json({ detail: 'Request was throttled.' }, 429)
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'rate-limit', code: 429, retryAfter: undefined })
    s.intercept = () => new Response('<html>a proxy’s page</html>', { status: 200 })
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'unreadable' })
    s.intercept = () => json({ count: 1, results: 'none' })
    expect(await readActivity(db, CHAIN, SAFE)).toEqual({ status: 'failed', reason: 'unreadable' })
  })

  it('leaves out transfers of nothing, rows of other Safes, rows that don’t parse; takes a transfer out in another’s transaction as sent', async () => {
    const { db } = await freshDb()
    const { s } = service()
    s.token(USDC, 'USDC', 6)
    const LOOK_ALIKE = getAddress(`${BOB.slice(0, 8)}${'0'.repeat(28)}${BOB.slice(-6)}`)
    const row = (hash: Hex, when: string, transfers: unknown[]) => ({ txType: 'ETHEREUM_TRANSACTION', executionDate: when, from: LOOK_ALIKE, to: USDC, data: '0x', txHash: hash, transfers })
    const usdc = (from: Address, to: Address, value: string, info: unknown = { type: 'ERC20', address: USDC, symbol: 'USDC', decimals: 6 }) => ({ type: 'ERC20_TRANSFER', from, to, value, tokenAddress: USDC, tokenInfo: info, transactionHash: label('x') })
    // address poisoning: nothing moved, from or to a look-alike
    s.index(SAFE, row(label('poison in'), at(1), [usdc(LOOK_ALIKE, SAFE, '0')]))
    s.index(SAFE, row(label('poison out'), at(2), [usdc(SAFE, LOOK_ALIKE, '0')]))
    // a transfer between two others, a hash that isn't one, a row of another Safe, one not executed, a kind it doesn't know
    s.index(SAFE, row(label('others'), at(3), [usdc(BOB, CAROL, '5')]))
    s.index(SAFE, row('0x1234', at(4), [usdc(BOB, SAFE, '5')]))
    s.index(SAFE, { ...listing(CAROL, safeTx({ to: BOB, value: 1n, nonce: 0n }), label('theirs'), { isExecuted: true, transactionHash: label('their tx'), executionDate: at(5) }), txType: 'MULTISIG_TRANSACTION' })
    s.index(SAFE, { ...listing(SAFE, safeTx({ to: BOB, value: 1n, nonce: 9n }), label('pending'), { isExecuted: false, executionDate: at(5) }), txType: 'MULTISIG_TRANSACTION' })
    s.index(SAFE, { txType: 'SAFE_OPERATION', executionDate: at(6) })
    s.index(SAFE, null)
    // a site that spends the Safe's allowance: a transfer out in its own transaction
    s.index(SAFE, row(label('pulled'), at(7), [usdc(SAFE, DAPP, '7000000')]))
    // a token without decimals at the service, whose RPC doesn't answer either, and one whose symbol isn't plain text
    s.index(SAFE, row(label('unknown token'), at(8), [usdc(CAROL, SAFE, '9', null)]))
    s.index(SAFE, row(label('odd symbol'), at(9), [usdc(CAROL, SAFE, '9', { symbol: 'US‮DC', decimals: 6 })]))
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map(shape)).toEqual([
      ['received', null, CAROL, '9 tokens', true],
      ['received', null, CAROL, null, true],
      ['sent', null, DAPP, '7000000 USDC', true],
    ])
  })

  it('shows what else moved in and out of the Safe in its own transaction: a swap’s tokens back, each token’s net, the call’s own transfer once', async () => {
    const { db } = await freshDb()
    const { s } = service()
    const WETH = addr('weth')
    s.token(USDC, 'USDC', 6)
    s.token(WETH, 'WETH', 18)
    // a swap through a site: 0.1 ETH paid, which the service lists too, and 250 USDC back
    executed(s, 0, { to: DAPP, value: parseEther('0.1'), data: '0x12345678' }, at(1))
    s.moves(label('safe tx 0'), { from: SAFE, to: DAPP, value: parseEther('0.1') }, { from: DAPP, to: SAFE, value: parseUnits('250', 6), token: USDC })
    // 100 USDC for 0.03 WETH, 10 USDC of it back: the net
    executed(s, 1, { to: DAPP, data: '0x12345678' }, at(2))
    s.moves(label('safe tx 1'), { from: SAFE, to: DAPP, value: parseUnits('100', 6), token: USDC }, { from: DAPP, to: SAFE, value: parseEther('0.03'), token: WETH }, { from: DAPP, to: SAFE, value: parseUnits('10', 6), token: USDC })
    // a token's transfer, which the service lists: shown once
    executed(s, 2, { to: USDC, data: transfer(CAROL, parseUnits('500', 6)) }, at(3))
    // a batch paying Bob and Carol: the ETH out as one
    executed(s, 3, batchTx([{ to: BOB, value: 1n, data: '0x' }, { to: CAROL, value: 2n, data: '0x' }], 3n), at(4))
    s.moves(label('safe tx 3'), { from: SAFE, to: BOB, value: 1n }, { from: SAFE, to: CAROL, value: 2n })
    // what nets to nothing, a transfer between two others, a transfer of nothing: nothing moved
    executed(s, 4, { to: DAPP, data: '0x12345678' }, at(5))
    s.moves(label('safe tx 4'), { from: SAFE, to: DAPP, value: 5n, token: USDC }, { from: DAPP, to: SAFE, value: 5n, token: USDC }, { from: BOB, to: CAROL, value: 7n }, { from: DAPP, to: SAFE, value: 0n, token: WETH })
    // a call that failed: what the service lists in it didn't move
    const failed = safeTx({ to: DAPP, value: 1n, data: '0x12345678', nonce: 5n })
    s.index(SAFE, {
      ...listing(SAFE, failed, label('safe tx 5'), { isExecuted: true, isSuccessful: false, transactionHash: label('chain tx 5'), executionDate: at(6) }),
      txType: 'MULTISIG_TRANSACTION',
      transfers: [{ type: 'ERC20_TRANSFER', from: DAPP, to: SAFE, value: '9', tokenAddress: USDC, tokenInfo: { symbol: 'USDC', decimals: 6 } }],
    })
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => [...shape(e), moves(e)])).toEqual([
      ['call', null, DAPP, '1 ETH', false, undefined],
      ['call', null, DAPP, null, true, undefined],
      ['batch', null, null, null, true, ['out 3 ETH']],
      ['sent', null, CAROL, '500000000 USDC', true, undefined],
      ['call', null, DAPP, null, true, ['out 90000000 USDC', `in ${parseEther('0.03')} WETH`]],
      ['call', null, DAPP, `${parseEther('0.1')} ETH`, true, ['in 250000000 USDC']],
    ])
    expect(p.entries[4].moved).toEqual([
      { way: 'out', value: 90_000000n, decimals: 6, symbol: 'USDC', token: USDC },
      { way: 'in', value: parseEther('0.03'), decimals: 18, symbol: 'WETH', token: WETH },
    ])
  })

  it('reads a token’s symbol and decimals from the chain where the service gives none, once a session for each token, all in one call and kept as Home keeps them', async () => {
    forgetTokenDetails()
    const { db } = await freshDb()
    const s = new QueueStandIn({ kind: 'service', base: chainById(CHAIN).service! })
    const chain = new ChainStandIn()
    stubNetwork(s, chain)
    await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
    const FROST = addr('frost')
    const ODD = addr('a token whose symbol isn’t plain text')
    const NOT = addr('a contract that isn’t a token')
    chain.setContract(FROST, token('FROST', 18))
    chain.setContract(ODD, token('US‮DC', 6))
    chain.setContract(NOT, () => {
      throw revert()
    })
    // the service knows none of them: FROST in twice, sent, and back from a swap
    s.receive(SAFE, { from: CAROL, value: parseEther('1500'), token: FROST, hash: label('frost in'), at: at(1) })
    s.receive(SAFE, { from: BOB, value: parseEther('2'), token: FROST, hash: label('frost in again'), at: at(2) })
    executed(s, 0, { to: FROST, data: transfer(BOB, parseEther('100')) }, at(3))
    executed(s, 1, { to: DAPP, value: parseEther('0.1'), data: '0x12345678' }, at(4))
    s.moves(label('safe tx 1'), { from: DAPP, to: SAFE, value: parseEther('50'), token: FROST })
    s.receive(SAFE, { from: CAROL, value: 9n, token: ODD, hash: label('odd in'), at: at(5) })
    s.receive(SAFE, { from: CAROL, value: 9n, token: NOT, hash: label('not a token in'), at: at(6) })
    const SYMBOL = encodeFunctionData({ abi: READS, functionName: 'symbol' })
    /** Each read at the chain: the tokens whose labels it asked, in one call (Multicall3's aggregate3) or on their own. */
    const tokenReads = () =>
      chain.asked
        .filter((a) => a.method === 'eth_call')
        .map((a) => {
          const to = getAddress(a.params[0].to)
          if (to !== MULTICALL3) return [to]
          const d = decodeFunctionData({ abi: multicall3Abi, data: a.params[0].data ?? a.params[0].input })
          return d.functionName === 'aggregate3' ? d.args[0].flatMap((c) => (c.callData === SYMBOL ? [getAddress(c.target)] : [])).sort() : []
        })
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => [...shape(e), moves(e)])).toEqual([
      ['received', null, CAROL, null, true, undefined],
      ['received', null, CAROL, '9 tokens', true, undefined],
      ['call', null, DAPP, `${parseEther('0.1')} ETH`, true, [`in ${parseEther('50')} FROST`]],
      ['sent', null, BOB, `${parseEther('100')} FROST`, true, undefined],
      ['received', null, BOB, `${parseEther('2')} FROST`, true, undefined],
      ['received', null, CAROL, `${parseEther('1500')} FROST`, true, undefined],
    ])
    expect(p.entries[3].amount).toEqual({ value: parseEther('100'), decimals: 18, symbol: 'FROST', token: FROST })
    // each token asked for its symbol and its decimals once, however many rows name it, in one read
    // (two reads a token before); none of the three is one the app knows, so each has a call of its
    // own (#195, lib/held-tokens.ts, readSafely)
    const three = [[FROST], [NOT], [ODD]]
    const sorted = (r: string[][]) => [...r].sort((a, b) => a.join().localeCompare(b.join()))
    expect(sorted(tokenReads())).toEqual(sorted(three))
    // read again: the tokens that answered aren't asked again; the one that didn't is
    await readActivity(db, CHAIN, SAFE)
    expect(sorted(tokenReads())).toEqual(sorted([...three, [NOT]]))
    // another session: the labels this browser keeps, as Home's (lib/held-tokens.ts); the one
    // without decimals isn't kept, and is asked again
    forgetTokenDetails()
    const again = await readActivity(db, CHAIN, SAFE)
    expect(sorted(tokenReads())).toEqual(sorted([...three, [NOT], [NOT]]))
    expect(again.status === 'ok' && again.entries.map((e) => [...shape(e), moves(e)])).toEqual(p.entries.map((e) => [...shape(e), moves(e)]))
  })

  it('names Arbitrum One’s USDT “USDT” where the service says “USD₮0”, as Home does; another token with that symbol stays “tokens” (#154)', async () => {
    const ARB = 42161
    const { db } = await freshDb()
    const s = new QueueStandIn({ kind: 'service', base: chainById(ARB).service! })
    stubNetwork(s)
    const USDT = PRICED[ARB].find((t) => t.symbol === 'USDT')!.token!
    const ODD = addr('another token that calls itself USD₮0')
    s.token(USDT, 'USD₮0', 6)
    s.token(ODD, 'USD₮0', 6)
    s.receive(SAFE, { from: CAROL, value: 25_000000n, token: USDT, hash: label('usdt in'), at: at(1) })
    s.receive(SAFE, { from: BOB, value: 3n, token: ODD, hash: label('odd in'), at: at(2) })
    executed(s, 0, { to: USDT, data: transfer(BOB, 5_000000n) }, at(3))
    const p = await readActivity(db, ARB, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map(shape)).toEqual([
      ['sent', null, BOB, '5000000 USDT', true],
      ['received', null, BOB, '3 tokens', true],
      ['received', null, CAROL, '25000000 USDT', true],
    ])
  })

  it('names the other party from the member’s own records first: their accounts, their address book, then its ENS name', () => {
    const WALLET = addr('your wallet')
    const TEAM = addr('a team safe')
    const UNNAMED = addr('another team safe')
    const accounts = [{ safe: WALLET, solo: true }, { safe: TEAM, name: 'Treasury' }, { safe: UNNAMED }]
    const book = new Map([
      [BOB.toLowerCase(), 'Bob'],
      [TEAM.toLowerCase(), 'Ops'],
    ])
    const ens = new Map<string, string | null>([
      [BOB.toLowerCase(), 'bob.eth'],
      [CAROL.toLowerCase(), 'carol.eth'],
      [DAPP.toLowerCase(), null],
    ])
    const name = (a: string) => partyName(a, accounts, book, ens)
    expect([WALLET, TEAM.toLowerCase(), UNNAMED, BOB, CAROL, DAPP, NEW_SIGNER].map(name)).toEqual([
      { name: 'Winterlock Wallet', from: 'account' },
      { name: 'Treasury', from: 'account' },
      { name: 'Safe', from: 'account' },
      { name: 'Bob', from: 'book' },
      { name: 'carol.eth', from: 'ens' },
      null,
      null,
    ])
  })

  it('reads ENS names only for the parties the member’s records don’t name, each address once a session', async () => {
    forgetNames()
    const REVERSE = parseAbi(['function reverse(bytes lookupAddress, uint256 coinType) view returns (string primary, address resolver, address reverseResolver)'])
    const NAMES: Record<string, string> = { [CAROL.toLowerCase()]: 'carol.eth', [BOB.toLowerCase()]: 'bob.eth', [DAPP.toLowerCase()]: 'Not-Normalized.eth' }
    const asked: string[] = []
    const request = async ({ method, params }: { method: string; params?: any }) => {
      if (method === 'eth_chainId') return toHex(CHAIN)
      const { to, data } = params[0] as { to: Address; data: Hex }
      expect(getAddress(to)).toBe(getAddress(ENS_RESOLVER[CHAIN]))
      const who = String(decodeFunctionData({ abi: REVERSE, data }).args[0]).toLowerCase()
      asked.push(who)
      if (!NAMES[who]) throw Object.assign(new Error('execution reverted'), { code: 3, data: '0x' })
      return encodeFunctionResult({ abi: REVERSE, functionName: 'reverse', result: [NAMES[who], getAddress(ENS_RESOLVER[CHAIN]), getAddress(ENS_RESOLVER[CHAIN])] })
    }
    const ctx: Ctx = { chain: chainById(CHAIN), rpcUrl: 'https://rpc.example', client: createPublicClient({ transport: custom({ request }, { retryCount: 0 }) }) as Ctx['client'] }
    const book = new Map([[BOB.toLowerCase(), 'Bob']])
    const accounts = [{ safe: SAFE }]
    const parties = [BOB, CAROL, CAROL, DAPP, SAFE, NEW_SIGNER]
    const got = await partyEnsNames(ctx, parties, accounts, book)
    // Bob is in the book and the Safe is the member's: not asked; a name not in its normalized form isn't shown
    expect(asked.sort()).toEqual([CAROL, DAPP, NEW_SIGNER].map((a) => a.toLowerCase()).sort())
    expect(Object.fromEntries(got)).toEqual({ [CAROL.toLowerCase()]: 'carol.eth', [DAPP.toLowerCase()]: null, [NEW_SIGNER.toLowerCase()]: null })
    // a second page with the same parties asks nothing more
    await partyEnsNames(ctx, parties, accounts, book)
    expect(asked).toHaveLength(3)
  })

  it('groups entries by day: today, yesterday, then the date, with the year when it isn’t this year’s', () => {
    const now = new Date(2026, 11, 13, 15, 0).getTime()
    const local = (y: number, m: number, d: number, h: number) => new Date(y, m, d, h).getTime()
    expect(dayOf(local(2026, 11, 13, 0), now).label).toBe('Today')
    expect(dayOf(local(2026, 11, 12, 23), now).label).toBe('Yesterday')
    expect(dayOf(local(2026, 11, 11, 9), now)).toEqual({ key: '2026-12-11', label: 'Fri 11 Dec' })
    expect(dayOf(local(2025, 11, 11, 9), now).label).toBe('Thu 11 Dec 2025')
    const e = (t: number) => ({ at: t }) as ActivityEntry
    expect(byDay([e(local(2026, 11, 13, 9)), e(local(2026, 11, 13, 8)), e(local(2026, 11, 11, 9))], now).map((d) => [d.label, d.entries.length])).toEqual([
      ['Today', 2],
      ['Fri 11 Dec', 1],
    ])
  })
})

/** A component's text as the eye reads it (`ear` false: nothing kept for a screen reader) or as a
 * screen reader says it (`ear`: nothing hidden from it), its function components called; nothing
 * here renders preact. */
function said(n: unknown, ear: boolean): string {
  if (typeof n === 'string' || typeof n === 'number') return String(n)
  if (Array.isArray(n)) return n.map((c) => said(c, ear)).join('')
  if (!n || typeof n !== 'object' || !('type' in n)) return ''
  const { type, props } = n as { type: unknown; props: Record<string, unknown> }
  if (typeof type === 'function') return said((type as (p: unknown) => unknown)(props), ear)
  if (ear ? props['aria-hidden'] === 'true' : String(props.class ?? '').split(' ').includes('sr-only')) return ''
  return said(props.children, ear)
}

/** The first element's props whose class names `cls`, its function components called. */
function find(n: unknown, cls: string): Record<string, unknown> | undefined {
  if (Array.isArray(n)) return n.map((c) => find(c, cls)).find(Boolean)
  if (!n || typeof n !== 'object' || !('type' in n)) return undefined
  const { type, props } = n as { type: unknown; props: Record<string, unknown> }
  if (typeof type === 'function') return find((type as (p: unknown) => unknown)(props), cls)
  if (String(props.class ?? '').split(' ').includes(cls)) return props
  return find(props.children, cls)
}

const NB = ' '
const ETH = { decimals: 18, symbol: 'ETH', token: null }
const eth = (v: string) => ({ ...ETH, value: parseEther(v) })
const usdc = (v: string) => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC })
const AT_SIZE: Fit = { step: false, compact: false }

describe('a swap, from the transfers Safe’s service lists alone', () => {
  const WETH = addr('weth')
  const known = (_token: Address, info: any) => (info ? { decimals: info.decimals, symbol: info.symbol } : null)
  const t = (from: Address, to: Address, value: bigint, token?: Address) =>
    token ? { type: 'ERC20_TRANSFER', from, to, value: value.toString(), tokenAddress: token, tokenInfo: { symbol: token === USDC ? 'USDC' : 'WETH', decimals: token === USDC ? 6 : 18 } } : { type: 'ETHER_TRANSFER', from, to, value: value.toString() }

  it('one token out and one other in: the swap, each its net; a refund nets against what was paid', () => {
    const s = swapOf([t(SAFE, DAPP, parseUnits('41.86', 6), USDC), t(DAPP, SAFE, parseEther('0.0278'), WETH)], SAFE, known)
    expect(s).toEqual({ out: { value: parseUnits('41.86', 6), decimals: 6, symbol: 'USDC', token: USDC }, in: { value: parseEther('0.0278'), decimals: 18, symbol: 'WETH', token: WETH } })
    const refunded = swapOf([t(SAFE, DAPP, parseEther('0.1')), t(DAPP, SAFE, parseUnits('250', 6), USDC), t(DAPP, SAFE, parseEther('0.01'))], SAFE, known)
    expect([refunded?.out.value, refunded?.out.symbol, refunded?.in.symbol]).toEqual([parseEther('0.09'), 'ETH', 'USDC'])
  })

  it('never guessed: not a swap where only one way moved, a third token moved, an NFT moved, a transfer can’t be read or a token’s details aren’t known', () => {
    // a payment out alone, and a token in alone
    expect(swapOf([t(SAFE, BOB, parseEther('1'))], SAFE, known)).toBeNull()
    expect(swapOf([t(BOB, SAFE, parseUnits('5', 6), USDC)], SAFE, known)).toBeNull()
    // two tokens out for one in, one out for two in
    expect(swapOf([t(SAFE, DAPP, 1n), t(SAFE, DAPP, 2n, USDC), t(DAPP, SAFE, 3n, WETH)], SAFE, known)).toBeNull()
    expect(swapOf([t(SAFE, DAPP, 1n), t(DAPP, SAFE, 2n, USDC), t(DAPP, SAFE, 3n, WETH)], SAFE, known)).toBeNull()
    // an NFT bought with ETH
    expect(swapOf([t(SAFE, DAPP, 1n), { type: 'ERC721_TRANSFER', from: DAPP, to: SAFE, tokenId: '7', tokenAddress: WETH }], SAFE, known)).toBeNull()
    // a transfer it can't read
    expect(swapOf([t(SAFE, DAPP, 1n), { type: 'ERC20_TRANSFER', from: DAPP, to: SAFE, value: 'lots', tokenAddress: USDC }], SAFE, known)).toBeNull()
    expect(swapOf([t(SAFE, DAPP, 1n), { type: 'ERC20_TRANSFER', from: 'nobody', to: SAFE, value: '2', tokenAddress: USDC }], SAFE, known)).toBeNull()
    // a token whose details aren't known
    expect(swapOf([t(SAFE, DAPP, 1n), { type: 'ERC20_TRANSFER', from: DAPP, to: SAFE, value: '2', tokenAddress: USDC }], SAFE, known)).toBeNull()
    // what nets to nothing, and transfers between others, don't count
    expect(swapOf([t(SAFE, DAPP, 5n, USDC), t(DAPP, SAFE, 5n, USDC), t(BOB, CAROL, 9n)], SAFE, known)).toBeNull()
    expect(swapOf([t(SAFE, DAPP, 5n, USDC), t(DAPP, SAFE, 5n, USDC), t(BOB, CAROL, 9n), t(SAFE, DAPP, 1n), t(DAPP, SAFE, 2n, WETH)], SAFE, known)?.out.symbol).toBe('ETH')
    expect(swapOf(undefined, SAFE, known)).toBeNull()
  })

  it('read with the activity: a swap where the service lists one, none on a failed call, a payment or a batch', async () => {
    const { db } = await freshDb()
    const { s } = service()
    const WETH2 = addr('weth')
    s.token(USDC, 'USDC', 6)
    s.token(WETH2, 'WETH', 18)
    executed(s, 0, { to: DAPP, value: parseEther('0.05'), data: '0x12345678' }, at(1))
    s.moves(label('safe tx 0'), { from: SAFE, to: DAPP, value: parseEther('0.05') }, { from: DAPP, to: SAFE, value: parseUnits('160.12', 6), token: USDC })
    executed(s, 1, { to: DAPP, data: '0x12345678' }, at(2))
    s.moves(label('safe tx 1'), { from: SAFE, to: DAPP, value: parseUnits('41.86', 6), token: USDC }, { from: DAPP, to: SAFE, value: parseEther('0.0278'), token: WETH2 })
    executed(s, 2, batchTx([{ to: BOB, value: 1n, data: '0x' }, { to: CAROL, value: 2n, data: '0x' }], 2n), at(3))
    s.moves(label('safe tx 2'), { from: SAFE, to: BOB, value: 1n }, { from: SAFE, to: CAROL, value: 2n })
    executed(s, 3, { to: DAPP, data: '0x12345678' }, at(4), false)
    s.moves(label('safe tx 3'), { from: SAFE, to: DAPP, value: 1n, token: USDC }, { from: DAPP, to: SAFE, value: 2n, token: WETH2 })
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => e.swap && `${e.swap.out.value} ${e.swap.out.symbol} → ${e.swap.in.value} ${e.swap.in.symbol}`)).toEqual([
      undefined,
      undefined,
      `41860000 USDC → ${parseEther('0.0278')} WETH`,
      `${parseEther('0.05')} ETH → 160120000 USDC`,
    ])
    expect(p.entries.map((e) => titleOf(e))).toEqual(['Contract call', 'Batch of 2', 'Swapped', 'Swapped'])
  })
})

describe('compact notation, past a row’s two sizes', () => {
  it('three significant digits, K, M, B or T past a thousand, rounded as the row rounds: down what came in, up what left', () => {
    expect(compactUnits(parseEther('1234567890'), 18)).toBe('1.23B')
    expect(compactUnits(parseEther('1234567890'), 18, 'up')).toBe('1.24B')
    expect(compactUnits(parseUnits('1234.56', 6), 6)).toBe('1.23K')
    expect(compactUnits(parseUnits('123456', 6), 6)).toBe('123K')
    expect(compactUnits(parseUnits('12345678', 6), 6)).toBe('12.3M')
    expect(compactUnits(parseUnits('160.12', 6), 6)).toBe('160')
    expect(compactUnits(parseUnits('160.12', 6), 6, 'up')).toBe('161')
    expect(compactUnits(parseEther('0.123456789'), 18)).toBe('0.123')
    expect(compactUnits(parseEther('0.0278'), 18)).toBe('0.0278')
    expect(compactUnits(parseEther('1234567890123456'), 18)).toBe('1,234T')
    // rounded up to a thousand of its unit: the next unit's
    expect(compactUnits(parseUnits('999999', 6), 6, 'up')).toBe('1M')
    expect(compactUnits(parseUnits('999.9', 6), 6, 'up')).toBe('1K')
    // the row's own figure where three digits would need more than six decimals, and below 0.000001
    expect(compactUnits(parseEther('0.0000012345'), 18)).toBe('0.000001')
    expect(compactUnits(1n, 18)).toBe(`<${NB}0.000001`)
  })
})

describe('an amount on a row: one line, the same look at any size', () => {
  const amount = (s: Shown, fit = AT_SIZE, titled = false) => [said(Amount({ s, fit, titled }), false), said(Amount({ s, fit, titled }), true)]

  it('in after a plus, out muted after a minus; a screen reader hears the exact amount after “received” or “sent”, unless the title says it', () => {
    expect(amount({ a: eth('0.05'), out: true, signed: true })).toEqual([`−0.05${NB}ETH`, 'sent 0.05 ETH'])
    expect(amount({ a: usdc('160.12'), out: false, signed: true })).toEqual([`+160.12${NB}USDC`, 'received 160.12 USDC'])
    expect(amount({ a: eth('0.2'), out: false, signed: true }, AT_SIZE, true)).toEqual([`+0.2${NB}ETH`, '0.2 ETH'])
    // rounded as a row writes it, heard exactly
    expect(amount({ a: eth('0.123456789'), out: true, signed: true })).toEqual([`−0.123457${NB}ETH`, 'sent 0.123456789 ETH'])
    expect(amount({ a: { ...ETH, value: 1n }, out: false, signed: true })).toEqual([`+${NB}<${NB}0.000001${NB}ETH`, 'received 0.000000000000000001 ETH'])
    // compact, heard exactly
    expect(amount({ a: { value: parseEther('1234567890'), decimals: 18, symbol: 'SHIB', token: USDC }, out: false, signed: true }, { step: true, compact: true })).toEqual([`+1.23B${NB}SHIB`, 'received 1234567890 SHIB'.replace('1234567890', '1,234,567,890')])
    const props = find(Amount({ s: { a: usdc('1234.56'), out: false, signed: true }, fit: { step: true, compact: true } }), 'activity-amount')!
    expect([props.class, props.title, props['data-compact']]).toEqual(['activity-amount activity-amount--step', `1,234.56 USDC, the token at ${USDC}`, 'true'])
    expect(find(Amount({ s: { a: eth('0.05'), out: true, signed: true }, fit: AT_SIZE }), 'activity-amount')!.class).toBe('activity-amount activity-amount--out')
  })

  it('a swap where an amount goes: what left after its minus, as every amount that left; what came in after “for”, no sign, at the second line’s size; heard as “… for …”', () => {
    const swap = { out: usdc('41.86'), in: { value: parseEther('0.0278'), decimals: 18, symbol: 'WETH', token: addr('weth') } }
    // beside "Swapped": "−41.86 USDC", 11 characters, at the row's size
    expect(fitAmounts([{ a: swap.out, out: true, signed: true }], ROOM.short)).toEqual(AT_SIZE)
    const got = SwapIn({ swap })
    expect([said(got, false), said(got, true)]).toEqual([`for 0.0278${NB}WETH`, 'for 0.0278 WETH'])
    // always at the second line's size, a step smaller; in the text colour, no sign
    const amount = find(got, 'activity-amount')!
    expect([amount.class, amount['data-way']]).toEqual(['activity-amount activity-amount--step', 'in'])
    // past its room after "for", 13 characters, in compact notation
    const big = SwapIn({ swap: { ...swap, in: usdc('1234567.89') } })
    expect([said(big, false), find(big, 'activity-amount')!['data-compact']]).toEqual([`for 1.23M${NB}USDC`, 'true'])
    expect(find(SwapIn({ swap: { ...swap, in: usdc('1234.56') } }), 'activity-amount')!['data-compact']).toBeUndefined()
  })

  it('a swap’s row: its art the two tokens, its title and what left on its first line, what came in and when on its second, and no other amount; a failed call’s, “Failed” and no amount', () => {
    const WETH = addr('weth')
    const swap = { out: usdc('41.86'), in: { value: parseEther('0.0278'), decimals: 18, symbol: 'WETH', token: WETH } }
    // as Safe's service lists a swap of USDC for WETH: what moved, and the swap read from it
    const e: ActivityEntry = { id: 's', kind: 'call', amount: null, moved: [{ ...swap.out, way: 'out' }, { ...swap.in, way: 'in' }], swap, party: DAPP, at: 0, hash: label('s'), explorer: null, ok: true }
    const row = Row({ r: pastRow(e), chain: CHAIN })
    const time = new Date(0).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
    // the art's two letter discs, then the words, each in its slot
    expect(said(row, false)).toBe(`UWSwapped−41.86${NB}USDCfor 0.0278${NB}WETH${time}`)
    // the network it happened on after the title, whose logo the art shows
    expect(said(row, true)).toBe(`Swapped on Sepolia41.86 USDCfor 0.0278 WETH${time}`)
    expect(find(row, 'activity-art')?.['data-art']).toBe('swap')
    // no party on a swap, nor its picture: what came in stands in the party's slot
    expect(find(row, 'addr-pic')).toBeUndefined()
    expect(find(row, 'activity-row__who')!['data-testid']).toBe('activity-for')
    const failed = Row({ r: pastRow({ ...e, swap: undefined, moved: undefined, amount: eth('0.02'), ok: false }), chain: CHAIN })
    expect(said(failed, false)).toContain('Contract callFailed')
    expect(find(failed, 'activity-amount')).toBeUndefined()
    expect(find(failed, 'activity-art')!['data-art']).toBe('token')
  })

  it('at the row’s size where it fits its room, a step smaller past that, then a step smaller in compact notation', () => {
    const s = (a: Shown['a'], out = false): Shown => ({ a, out, signed: true })
    const shib = (v: string): Shown => ({ a: { value: parseEther(v), decimals: 18, symbol: 'SHIB', token: USDC }, out: false, signed: true })
    // the ledger beside "Received": 13 characters, then 15
    expect(amountText(s(eth('0.5')))).toBe('+0.5 ETH')
    expect(fitAmounts([s(eth('0.5'))], ROOM.short)).toEqual(AT_SIZE)
    expect(fitAmounts([s(usdc('160.12'))], ROOM.short)).toEqual(AT_SIZE)
    expect(amountText(s(usdc('1234.56')))).toBe('+1,234.56 USDC')
    expect(fitAmounts([s(usdc('1234.56'))], ROOM.short)).toEqual({ step: true, compact: false })
    expect(amountText(s(usdc('1234567.89')))).toBe('+1,234,567 USDC')
    expect(fitAmounts([s(usdc('1234567.89'))], ROOM.short)).toEqual({ step: true, compact: false })
    expect(amountText(s(usdc('12345678.9')))).toBe('+12,345,678 USDC')
    expect(fitAmounts([s(usdc('12345678.9'))], ROOM.short)).toEqual({ step: true, compact: true })
    expect(amountText(shib('1234567890'))).toBe('+1,234,567,890 SHIB')
    expect(fitAmounts([shib('1234567890')], ROOM.short)).toEqual({ step: true, compact: true })
    expect(amountText(shib('1234567890'), true)).toBe('+1.23B SHIB')
    // beside "Contract call": 10, then 11
    expect(fitAmounts([s(eth('0.02'), true)], ROOM.long)).toEqual(AT_SIZE)
    expect(fitAmounts([s(usdc('160.1'))], ROOM.long)).toEqual({ step: true, compact: false })
    expect(amountText(s(usdc('160.12')))).toBe('+160.12 USDC')
    expect(fitAmounts([s(usdc('160.12'))], ROOM.long)).toEqual({ step: true, compact: true })
    // the sign and "<" count: "+ < 0.000001 ETH" is 16
    expect(amountText(s({ ...ETH, value: 1n }))).toBe(`+${NB}<${NB}0.000001 ETH`)
    expect(fitAmounts([s({ ...ETH, value: 1n })], ROOM.short)).toEqual({ step: true, compact: true })
    // the count of what else moved beside it, 3 characters
    expect(fitAmounts([s(eth('0.02'), true)], ROOM.long, 3)).toEqual({ step: true, compact: true })
    expect(fitAmounts([s(eth('0.2'), true)], ROOM.long, 3)).toEqual({ step: true, compact: false })
    expect(fitAmounts([], ROOM.short)).toEqual(AT_SIZE)
  })

  it('a row holds its rooms in Chrome’s 320 px side panel, measured with the design copy’s tokens', () => {
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const px = (name: string): number => {
      const v = tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
      const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
      if (ref) return px(ref[1])
      return v.endsWith('rem') ? parseFloat(v) * 16 : parseFloat(v)
    }
    // DM Mono's every character is 600 of its 1000 units
    const ch = (size: string) => 0.6 * px(size)
    // the words: the panel less the screen's sides, the row's padding, the art (one size, the large
    // picture's) and its gap
    const words = 320 - 2 * px('--screen-side') - 2 * px('--space-2') - px('--picture-lg') - px('--space-3')
    expect(words).toBe(228)
    // each line's words: the grid's first column, the party's picture's, and its gap out
    const line = words - px('--picture') - px('--space-2')
    expect(line).toBe(196)
    // beside the title (Atkinson Hyperlegible Next semibold at 16 px, measured shaped: "Received"
    // and "Swapped" 67.0 px, "Contract call" 93.9) and the gap before the amount
    const beside = (title: number) => line - title - px('--space-3')
    const fits = (room: number, size: string) => Math.floor(room / ch(size))
    expect(ROOM.short).toEqual([fits(beside(67.0), '--text-mono'), fits(beside(67.0), '--text-mono-long')])
    expect(ROOM.long).toEqual([fits(beside(93.9), '--text-mono'), fits(beside(93.9), '--text-mono-long')])
    // a swap's what came in, at the small size alone: after "for " (19.0 px at the small size) and
    // 12 px before the time at its widest, "08:28 PM" (56.2 px), measured in Chrome
    const after = line - 19.0 - px('--space-3') - 56.2
    expect(ROOM.for).toEqual([fits(after, '--text-mono-long'), fits(after, '--text-mono-long')])
    // the count after an amount, "+2" (15.0 px at the small size) and its gap, is under 3 characters
    for (const size of ['--text-mono', '--text-mono-long']) expect(15.0 + px('--space-1')).toBeLessThanOrEqual(3 * ch(size))
  })

  it('the design copy keeps the amount to one line and no longer moves it under the words', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (selector: string) => {
      const at = css.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return css.slice(at, css.indexOf('}', at))
    }
    expect(rule('.activity-amount')).toContain('white-space: nowrap;')
    expect(rule('.activity-amount--step')).toContain('font-size: var(--text-mono-long);')
    expect(rule('.activity-amount__figure')).toContain('flex: none;')
    expect(rule('.activity-amount__unit')).toContain('text-overflow: ellipsis;')
    expect(css).not.toContain('.activity-row--long')
    // the swap's two tokens stand still with reduced motion
    expect(css).toMatch(/@media \(prefers-reduced-motion: reduce\) \{\s*\.activity-art__token \{\s*animation: none;/)
  })
})

describe('the list’s groups: To sign, Waiting, History', () => {
  const item = (n: number, mine: boolean, confirmations: number, hashOk = true) => ({ n, mine, confirmations, hashOk })

  it('To sign: what this browser’s signer hasn’t signed and still needs a signature; Waiting, the rest, in the queue’s order', () => {
    const items = [item(3, false, 1), item(4, true, 1), item(5, false, 2), item(6, false, 0, false), item(7, false, 0)]
    const g = pendingGroups(items, 2, true)
    expect([g.toSign.map((i) => i.n), g.waiting.map((i) => i.n)]).toEqual([
      [3, 7],
      [4, 5, 6],
    ])
    // a browser whose signer isn't one of the Safe's: nothing to sign
    expect(pendingGroups(items, 2, false).toSign).toEqual([])
    expect(pendingGroups([], 2, true)).toEqual({ toSign: [], waiting: [] })
  })

  it('a waiting entry’s row: what it will do, its amount muted after a minus, its signatures, its screen here', async () => {
    const { db } = await freshDb()
    const net = stubNetwork(new ChainStandIn())
    void net
    const tx = safeTx({ to: BOB, value: parseEther('0.25'), nonce: 3n })
    const broken = { hash: label('broken') as Hex, hashOk: false, service: { safeTxHash: label('listed') }, tx, decoding: { decoded: { kind: 'eth', to: BOB, value: 1n } as any }, confirmations: 0, mine: false }
    const rows = await pendingEntries(db, CHAIN, [{ hash: label('a') as Hex, hashOk: true, service: { safeTxHash: label('a') }, tx, decoding: { decoded: { kind: 'eth', to: BOB, value: parseEther('0.25') } as any }, confirmations: 1, mine: false }, broken], 2)
    expect(rows.map((r) => [r.id, r.kind, r.party, r.amount && `${r.amount.value} ${r.amount.symbol}`, r.signed, r.of, r.broken])).toEqual([
      [label('a'), 'sent', BOB, `${parseEther('0.25')} ETH`, 1, 2, false],
      [label('listed'), 'other', null, null, 0, 2, true],
    ])
    const r = waitingRow({ ...rows[0], chain: CHAIN }, SAFE, CHAIN)
    expect([r.title, r.href, r.external, r.amounts.map((s) => amountText(s)), r.when]).toEqual(['Send', `#/safe/${CHAIN}/${SAFE}/tx/${label('a')}`, false, ['−0.25 ETH'], { signed: 1, of: 2 }])
    expect(waitingRow({ ...rows[1], chain: CHAIN }, SAFE, CHAIN).title).toBe('Broken or forged')
    expect(titleOf({ kind: 'signers', change: 'add' }, true)).toBe('Add signer')
    expect(titleOf({ kind: 'signers', change: 'swap' }, true)).toBe('Replace signer')
    expect(titleOf({ kind: 'signers', change: 'swap' })).toBe('Signer replaced')
  })

  it('a past entry’s row opens the explorer in a new tab; a failed one shows what it would have moved nowhere', () => {
    const e: ActivityEntry = { id: 'x', kind: 'call', amount: eth('0.02'), moved: [{ ...usdc('5'), way: 'in' }], party: DAPP, at: 0, hash: label('h'), explorer: 'https://sepolia.etherscan.io/tx/0x', ok: true }
    const r = pastRow(e)
    expect([r.title, r.external, r.short, r.amounts.map((s) => amountText(s))]).toEqual(['Contract call', true, false, ['−0.02 ETH', '+5 USDC']])
    expect(pastRow({ ...e, kind: 'received' }).short).toBe(true)
  })

  it('the filter’s mark while it filters: the setting activity:filterMark, the dot where none is set', async () => {
    const { db } = await freshDb()
    expect(await filterMark(db)).toBe('dot')
    expect(FILTER_MARKS).toEqual(['dot', 'invert', 'count'])
    for (const mark of FILTER_MARKS) {
      await putSetting(db, FILTER_MARK_KEY, mark)
      expect(await filterMark(db)).toBe(mark)
    }
    await putSetting(db, FILTER_MARK_KEY, 'another')
    expect(await filterMark(db)).toBe('dot')
  })

  it('the second line’s end: the setting activity:rowEnd, the time where none is set; the value, today’s price of the first line’s amount', async () => {
    const { db } = await freshDb()
    expect(await rowEnd(db)).toBe('time')
    expect(ROW_ENDS).toEqual(['time', 'value'])
    for (const end of ROW_ENDS) {
      await putSetting(db, ROW_END_KEY, end)
      expect(await rowEnd(db)).toBe(end)
    }
    await putSetting(db, ROW_END_KEY, 'another')
    expect(await rowEnd(db)).toBe('time')
    // the value of what the first line shows: its amount, a swap's what left; none on a failed call
    // or where nothing moved, nor for a token without a price
    const q = { usd: { 'coingecko:ethereum': 3000, 'coingecko:usd-coin': 0.9999 }, pct: null, days: null, hours: null }
    const at = { id: 'x', party: DAPP, at: 0, hash: label('v'), explorer: null, ok: true }
    // on Ethereum, which prices ETH and its USDC
    const USDC1 = getAddress('0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48')
    const usdc1 = (v: string) => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC1 })
    expect(valueOf(pastRow({ ...at, kind: 'received', amount: eth('0.5') }), 1, q)).toBe(1500)
    expect(valueOf(pastRow({ ...at, kind: 'call', amount: null, swap: { out: usdc1('41.86'), in: eth('0.0139') } }), 1, q)).toBeCloseTo(41.86 * 0.9999)
    expect(valueOf(pastRow({ ...at, kind: 'call', amount: eth('0.5'), ok: false }), 1, q)).toBeNull()
    expect(valueOf(pastRow({ ...at, kind: 'call', amount: null }), 1, q)).toBeNull()
    expect(valueOf(pastRow({ ...at, kind: 'received', amount: { value: 1n, decimals: 18, symbol: 'FROST', token: addr('frost') } }), 1, q)).toBeNull()
    // a network without prices
    expect(valueOf(pastRow({ ...at, kind: 'received', amount: eth('0.5') }), CHAIN, q)).toBeNull()
  })
})

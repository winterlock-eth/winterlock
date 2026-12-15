// A Safe's activity from Safe's Transaction Service (lib/activity.ts), against the service's
// stand-in (queue-stand-in.ts): what each kind of entry becomes, the pages, the switch in Settings,
// the service failing or asking to wait, and what is left out; what else moved in the Safe's own
// transactions; a token's details from the chain where the service gives none, read once a
// session; and the name over the other party. On the screen (screens/activity.tsx), the sign before
// an amount and what a screen reader hears in its place, and the amounts under the words where a
// piece of them is too wide to stand beside them (#182).

import { readFileSync } from 'node:fs'
import { type Address, type Hex, createPublicClient, custom, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, keccak256, multicall3Abi, parseAbi, parseEther, parseUnits, toBytes, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type ActivityEntry, byDay, dayOf, forgetTokenDetails, partyEnsNames, partyName, readActivity } from '../src/lib/activity'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { putSetting } from '../src/lib/db'
import { ENS_RESOLVER, forgetNames } from '../src/lib/ens'
import { ownerChangeData } from '../src/lib/owner-calls'
import { batchTx, cancelTx, safeTx } from '../src/lib/safe'
import { PRICED } from '../src/lib/prices'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { Moved, SIDE_CHARS, amountText, amountsClass } from '../src/screens/activity'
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

describe('an amount on a row', () => {
  const ETH = { decimals: 18, symbol: 'ETH', token: null }
  const amount = (props: Parameters<typeof Moved>[0]) => [said(Moved(props), false), said(Moved(props), true)]

  it('in after a plus, out after a minus, read as “received” and “sent”; a failed one without either', () => {
    // a swap: the ETH it paid over the USDC that came back
    expect(amount({ a: { ...ETH, value: parseEther('0.05') }, out: true, ok: true })).toEqual(['−0.05 ETH', 'sent 0.05 ETH'])
    expect(amount({ a: { value: parseUnits('160.12', 6), decimals: 6, symbol: 'USDC', token: USDC }, out: false, ok: true })).toEqual(['+160.12 USDC', 'received 160.12 USDC'])
    // a row whose title says it already, “Received” or “Sent”: the sign alone
    expect(amount({ a: { ...ETH, value: parseEther('0.2') }, out: false, ok: true, titled: true })).toEqual(['+0.2 ETH', '0.2 ETH'])
    expect(amount({ a: { ...ETH, value: parseEther('0.2') }, out: true, ok: true, titled: true })).toEqual(['−0.2 ETH', '0.2 ETH'])
    // a failed transaction: nothing moved
    expect(amount({ a: { ...ETH, value: parseEther('0.02') }, out: true, ok: false })).toEqual(['0.02 ETH', '0.02 ETH'])
  })

  /** The title on hover: the first an element of the amount carries. */
  function hover(n: unknown): string | undefined {
    if (Array.isArray(n)) return n.map(hover).find((t) => t !== undefined)
    if (!n || typeof n !== 'object' || !('type' in n)) return undefined
    const { type, props } = n as { type: unknown; props: Record<string, unknown> }
    if (typeof type === 'function') return hover((type as (p: unknown) => unknown)(props))
    return typeof props.title === 'string' ? props.title : hover(props.children)
  }

  it('as a row writes it, in and out (#202): at most six decimals, what left rounded up, below 0.000001 "< 0.000001" after the sign and a space, and the exact amount then read in its place', () => {
    const NB = '\u00a0'
    const usdc = (v: string) => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC })
    for (const [a, way, shown, heard, title] of [
      // 1 wei: it was "+0.000000000000000001 ETH" in and "−less than 0.000001 ETH" out
      [{ ...ETH, value: 1n }, 'in', `+${NB}<${NB}0.000001 ETH`, 'received 0.000000000000000001 ETH', '0.000000000000000001 ETH'],
      [{ ...ETH, value: 1n }, 'out', `−${NB}<${NB}0.000001 ETH`, 'sent 0.000000000000000001 ETH', '0.000000000000000001 ETH'],
      // 0.0000005 ETH: it was "+0.0000005 ETH" in and "−less than 0.000001 ETH" out
      [{ ...ETH, value: parseEther('0.0000005') }, 'in', `+${NB}<${NB}0.000001 ETH`, 'received 0.0000005 ETH', '0.0000005 ETH'],
      [{ ...ETH, value: parseEther('0.0000005') }, 'out', `−${NB}<${NB}0.000001 ETH`, 'sent 0.0000005 ETH', '0.0000005 ETH'],
      // as before: six decimals, down in and up out
      [{ ...ETH, value: parseEther('0.123456789') }, 'in', '+0.123456 ETH', 'received 0.123456 ETH', '0.123456789 ETH'],
      [{ ...ETH, value: parseEther('0.123456789') }, 'out', '−0.123457 ETH', 'sent 0.123457 ETH', '0.123456789 ETH'],
      [usdc('1234.56'), 'in', '+1,234.56 USDC', 'received 1,234.56 USDC', `1,234.56 USDC, the token at ${USDC}`],
      [usdc('1234.56'), 'out', '−1,234.56 USDC', 'sent 1,234.56 USDC', `1,234.56 USDC, the token at ${USDC}`],
      // past six decimals: 0.0000012345 ETH was "+0.0000012345" and "−0.0000012345"
      [{ ...ETH, value: parseEther('0.0000012345') }, 'in', '+0.000001 ETH', 'received 0.000001 ETH', '0.0000012345 ETH'],
      [{ ...ETH, value: parseEther('0.0000012345') }, 'out', '−0.000002 ETH', 'sent 0.000002 ETH', '0.0000012345 ETH'],
    ] as const) {
      const out = way === 'out'
      expect(amount({ a, out, ok: true }), `${a.value} ${way}`).toEqual([shown, heard])
      expect(amountText(a, out, true)).toBe(shown)
      expect(hover(Moved({ a, out, ok: true }))).toBe(title)
      // a row titled "Received" or "Sent": the amount alone
      expect(said(Moved({ a, out, ok: true, titled: true }), true)).toBe(heard.replace(/^(received|sent) /, ''))
    }
    // the exact amount 0.000001 shows as it is, one wei over it out as 0.000002
    expect(amountText({ ...ETH, value: 10n ** 12n }, true, true)).toBe('−0.000001 ETH')
    expect(amountText({ ...ETH, value: 10n ** 12n + 1n }, true, true)).toBe('−0.000002 ETH')
    expect(amountText({ ...ETH, value: 10n ** 12n - 1n }, false, true)).toBe(`+${NB}<${NB}0.000001 ETH`)
    // a failed transaction's dust: no sign, nothing moved
    expect(amount({ a: { ...ETH, value: 1n }, out: true, ok: false })).toEqual([`<${NB}0.000001 ETH`, '0.000000000000000001 ETH'])
  })
})

describe('the amounts under the words where a piece of them doesn’t fit beside them (#182)', () => {
  const ETH = { decimals: 18, symbol: 'ETH', token: null }
  const usdc = (v: string) => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC })
  const eth = (v: string) => ({ ...ETH, value: parseEther(v) })
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }
  /** A length token in px, through the var() it names. */
  const px = (name: string): number => {
    const v = tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
    const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
    if (ref) return px(ref[1])
    return v.endsWith('rem') ? parseFloat(v) * 16 : parseFloat(v)
  }

  it('the longest piece, the sign counted: 7 characters beside the words, 8 to 12 under them in the 320 px side panel, 13 at any width', () => {
    const cls = (a: Parameters<typeof amountText>[0], out = false, ok = true) => amountsClass([amountText(a, out, ok)])
    expect(amountText(eth('1.2345'), false, true)).toBe('+1.2345 ETH')
    expect(cls(eth('1.2345'))).toBe('')
    expect(cls(usdc('160.12'))).toBe('')
    expect(amountText(eth('1.23456'), false, true)).toBe('+1.23456 ETH')
    expect(cls(eth('1.23456'))).toBe('activity-row--long')
    expect(cls(usdc('1234.56'))).toBe('activity-row--long')
    expect(cls(usdc('123456'))).toBe('activity-row--long')
    expect(cls(eth('0.123456'))).toBe('activity-row--long')
    // at most six decimals as a row writes them (#202): "+0.000012", 9
    expect(amountText(eth('0.000012345'), false, true)).toBe('+0.000012 ETH')
    expect(cls(eth('0.000012345'))).toBe('activity-row--long')
    expect(amountText(usdc('123456789'), false, true)).toBe('+123,456,789 USDC')
    expect(cls(usdc('123456789'))).toBe('activity-row--long')
    expect(amountText(usdc('1234567890'), false, true)).toBe('+1,234,567,890 USDC')
    expect(cls(usdc('1234567890'))).toBe('activity-row--longer')
    expect(cls(usdc('1234567890'), true, false)).toBe('activity-row--longer')
    // the sign counts: received or sent, "+0.12345" is 8; failed, nothing moved and no sign, 7
    expect(cls(eth('0.12345'))).toBe('activity-row--long')
    expect(cls(eth('0.12345'), true)).toBe('activity-row--long')
    expect(amountText(eth('0.12345'), true, false)).toBe('0.12345 ETH')
    expect(cls(eth('0.12345'), true, false)).toBe('')
  })

  it('a piece is what keeps to one line: the sign, "<" and the figure are one, a symbol counts as one', () => {
    const NB = '\u00a0'
    // "+ < 0.000001", 12: under the words in the 320 px side panel, beside them from 20.5rem; 1 wei
    // in was "+0.000000000000000001", 21, under them at any width (#202)
    for (const out of [false, true]) {
      expect(amountText({ ...ETH, value: 1n }, out, true)).toBe(`${out ? '−' : '+'}${NB}<${NB}0.000001 ETH`)
      expect(amountsClass([amountText({ ...ETH, value: 1n }, out, true)])).toBe('activity-row--long')
      expect(amountsClass([amountText({ ...ETH, value: parseEther('0.0000005') }, out, true)])).toBe('activity-row--long')
    }
    // failed, "< 0.000001", 10
    expect(amountsClass([amountText({ ...ETH, value: 1n }, true, false)])).toBe('activity-row--long')
    expect(amountsClass(['+5 aEthWETH'])).toBe('activity-row--long')
    expect(amountsClass(['+5 USDC'])).toBe('')
    // the row's longest amount decides: a swap's USDC back
    expect(amountsClass([amountText(eth('0.05'), true, true), amountText(usdc('1234.56'), false, true)])).toBe('activity-row--long')
    expect(amountsClass([])).toBe('')
  })

  it('the text measured is the text the row shows', () => {
    for (const [a, out, ok] of [
      [eth('0.05'), true, true],
      [usdc('160.12'), false, true],
      [usdc('1234.56'), false, true],
      [eth('0.0000123456'), true, false],
      [{ ...ETH, value: 1n }, true, true],
      [{ ...ETH, value: 1n }, false, true],
      [{ ...ETH, value: 1n }, true, false],
      [eth('0.0000005'), false, true],
      [eth('0.123456789'), true, true],
      [eth('0.123456789'), false, true],
      [usdc('1234.56'), true, true],
    ] as const)
      expect(said(Moved({ a, out, ok, titled: true }), false)).toBe(amountText(a, out, ok))
  })

  it('the column beside the words holds 7 characters at 320 px and 12 from 20.5rem; under the words, 26 at 320 px', () => {
    // DM Mono's every character is 600 of its 1000 units, at the amount's size
    const ch = 0.6 * px('--text-mono')
    // the words' least width: the 24 px picture, its 8 px and a short address at the small size
    const words = px('--picture') + px('--space-2') + 15 * 0.6 * px('--text-small')
    // the panel less the screen's sides, the row's padding, the mark and the gaps between the columns
    const row = (panel: number, gaps: number) => panel - 2 * px('--screen-side') - 2 * px('--space-2') - px('--space-8') - gaps * px('--space-3')
    const beside = (panel: number) => row(panel, 2) - words
    expect([beside(320), beside(360)]).toEqual([63, 103])
    expect(Math.floor(beside(320) / ch)).toBe(SIDE_CHARS.narrow)
    expect(Math.floor(beside(360) / ch)).toBe(SIDE_CHARS.wide)
    // .activity, the container, is 20.5rem in a 360 px panel and narrower in the 320 px one
    expect(360 - 2 * px('--screen-side')).toBe(20.5 * 16)
    expect(row(320, 1)).toBe(224)
    expect(Math.floor(row(320, 1) / ch)).toBe(26)
  })

  it('the design copy sets them under the words: --long under 20.5rem, --longer at any width, the mark beside both lines', () => {
    expect(rule('.activity-row')).toContain('grid-template-areas: "mark main side";')
    for (const [part, area] of [['mark', 'mark'], ['main', 'main'], ['side', 'side']]) expect(rule(`.activity-row__${part}`)).toContain(`grid-area: ${area};`)
    const narrow = css.match(/\n@container \(width < 20\.5rem\) \{\n {2}\.activity-row--long \{([^}]*)\}\n\}/)
    expect(narrow).not.toBeNull()
    for (const body of [narrow![1], rule('.activity-row--longer')]) {
      expect(body).toContain('grid-template-columns: auto minmax(min-content, 1fr);')
      expect(body).toContain('grid-template-areas: "mark main" "mark side";')
      expect(body).toContain('row-gap: var(--space-1);')
    }
  })
})

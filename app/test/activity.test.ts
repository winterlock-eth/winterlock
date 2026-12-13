// A Safe's activity from Safe's Transaction Service (lib/activity.ts), against the service's
// stand-in (queue-stand-in.ts): what each kind of entry becomes, the pages, the switch in Settings,
// the service failing or asking to wait, and what is left out.

import { type Address, type Hex, encodeFunctionData, getAddress, keccak256, parseAbi, parseEther, parseUnits, toBytes } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type ActivityEntry, byDay, dayOf, readActivity } from '../src/lib/activity'
import { chainById } from '../src/lib/chains'
import { ownerChangeData } from '../src/lib/owner-calls'
import { batchTx, cancelTx, safeTx } from '../src/lib/safe'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { json, stubNetwork } from './chain-stand-in'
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
    // a token without decimals at the service, and one whose symbol isn't plain text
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

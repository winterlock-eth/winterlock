// A transaction's details (screens/activity-detail.tsx; design/components.css, 52): what an entry
// keeps of a multisig transaction for them, the one read they make (the receipt, for the fee), the
// route from a History row and back, the explorer's name, and the view, A, the plain list (Q162), its
// function components called and the tree walked, as activity-markup.test.ts does.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, decodeFunctionData, encodeFunctionResult, getAddress, keccak256, padHex, parseAbi, parseEther, parseUnits, toBytes, toEventSelector, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { type ActivityEntry, type FeePaid, type PartyName, detailPage, entryOf, explorerName, feeOf, forgetTokenDetails, readActivity } from '../src/lib/activity'
import { chainById } from '../src/lib/chains'
import { safeTxData } from '../src/lib/confirmations'
import { ownerChangeData } from '../src/lib/owner-calls'
import { putSetting } from '../src/lib/db'
import { safeTx } from '../src/lib/safe'
import { page } from '../src/play/catalog'
import { STATES } from '../src/play/states'
import { historyRow } from '../src/screens/activity'
import { ActivityDetail, DETAIL_TEXTS, DetailView } from '../src/screens/activity-detail'
import { Screen, ScreenFoot, copyBare } from '../src/ui'
import { ChainStandIn, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'
import { QueueStandIn, listing } from './queue-stand-in'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: () => {},
  useRef: (v: unknown) => ({ current: v }),
  useId: () => 'id',
  useContext: () => null,
}))

afterEach(() => vi.unstubAllGlobals())

const CHAIN = 11155111
const label = (s: string): Hex => keccak256(toBytes(`activity detail test: ${s}`))
const addr = (s: string): Address => getAddress(`0x${label(s).slice(26)}`)
const SAFE = addr('safe')
const BOB = addr('bob')
const YOU = addr('you')
const RELAY = addr('relayer')
const NEW_SIGNER = addr('new signer')
const USDC = addr('usdc')
const SUCCESS = toEventSelector('ExecutionSuccess(bytes32,uint256)')
const FAILURE = toEventSelector('ExecutionFailure(bytes32,uint256)')
const READS = parseAbi(['function symbol() view returns (string)', 'function decimals() view returns (uint8)'])

function service() {
  const s = new QueueStandIn({ kind: 'service', base: chainById(CHAIN).service! })
  const net = stubNetwork(s)
  return { s, asked: net.asked }
}

describe('what an entry keeps for its details', () => {
  it('a multisig transaction keeps its nonce, its SafeTx hash hashed here, the signers listed once, the threshold and its refund’s token with its symbol and decimals as the service lists them', async () => {
    const { db } = await freshDb()
    const { s } = service()
    const tx = safeTx({ to: BOB, value: parseEther('0.25'), nonce: 4n, gasPrice: 1n, gasToken: USDC, refundReceiver: RELAY })
    s.token(USDC, 'USDC', 6)
    s.moves(label('listed hash'), { from: SAFE, to: RELAY, value: 420n, token: USDC })
    const confirmation = (owner: Address) => ({ owner, signature: null, signatureType: 'EOA', submissionDate: '2026-12-10T00:00:00Z' })
    s.put(
      listing(SAFE, tx, label('listed hash'), {
        isExecuted: true,
        isSuccessful: true,
        transactionHash: label('chain tx'),
        executionDate: '2026-12-10T10:00:00Z',
        confirmationsRequired: 2,
        confirmations: [confirmation(YOU), confirmation(BOB), confirmation(YOU)],
      }),
    )
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries[0].safeTx).toEqual({ nonce: 4, hash: keccak256(safeTxData(CHAIN, SAFE, tx)), signed: [YOU, BOB], threshold: 2, refund: { token: USDC, label: { symbol: 'USDC', decimals: 6 } } })
  })

  it('a refund in a token neither the service nor the price list knows: its symbol and decimals from the chain, as a row’s token’s (#293)', async () => {
    forgetTokenDetails()
    const { db } = await freshDb()
    const s = new QueueStandIn({ kind: 'service', base: chainById(CHAIN).service! })
    const chain = new ChainStandIn()
    stubNetwork(s, chain)
    await putSetting(db, `rpc:${CHAIN}`, chain.rpcUrl)
    const TIP = addr('a token outside the price list')
    chain.setContract(TIP, (data) => {
      const { functionName } = decodeFunctionData({ abi: READS, data })
      return encodeFunctionResult({ abi: READS, functionName, result: functionName === 'symbol' ? 'TIP' : 9 } as never)
    })
    const tx = safeTx({ to: BOB, value: parseEther('0.25'), nonce: 4n, gasPrice: 1n, gasToken: TIP, refundReceiver: RELAY })
    s.put(listing(SAFE, tx, label('tip hash'), { isExecuted: true, isSuccessful: true, transactionHash: label('tip tx'), executionDate: '2026-12-10T10:00:00Z' }))
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    const entry = p.entries[0]
    expect(entry.safeTx?.refund).toEqual({ token: TIP, label: { symbol: 'TIP', decimals: 9 } })
    const fee = text(one(view({ entry, fee: { ...PAID_BACK, refund: 1_500_000_000n } }), 'activity-detail-fee')).slice(DETAIL_TEXTS.fee.length)
    expect(fee).toBe('1.5 TIPPaid by this account to the relayer')
  })

  it('a signer change keeps the threshold it sets; a transfer in keeps no SafeTx facts', async () => {
    const { db } = await freshDb()
    const { s } = service()
    const add = safeTx({ to: SAFE, data: ownerChangeData([], { kind: 'add', owner: NEW_SIGNER, threshold: 2 }), nonce: 0n })
    s.put(listing(SAFE, add, label('add'), { isExecuted: true, isSuccessful: true, transactionHash: label('add tx'), executionDate: '2026-12-10T09:00:00Z' }))
    s.receive(SAFE, { from: BOB, value: parseEther('0.5'), hash: label('in'), at: '2026-12-10T11:00:00Z' })
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    const [received, added] = p.entries
    expect([received.kind, received.safeTx, added.kind, added.threshold, added.replaced, added.safeTx?.refund, added.safeTx?.threshold]).toEqual(['received', undefined, 'signers', 2, undefined, null, null])
  })

  it('the details take the entry Activity read with no request; opened afresh, the first page once', async () => {
    const { db } = await freshDb()
    const { s, asked } = service()
    s.receive(SAFE, { from: BOB, value: parseEther('0.5'), hash: label('kept'), at: '2026-12-10T11:00:00Z' })
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    const n = asked.length
    expect(await entryOf(db, CHAIN, SAFE, p.entries[0].id)).toBe(p.entries[0])
    expect(asked.length).toBe(n)
    expect(await entryOf(db, CHAIN, SAFE, 'not listed')).toBeNull()
    expect(asked.length).toBe(n + 1)
  })
})

describe('the fee, from the receipt', () => {
  const HASH = label('safe tx hash')
  const receipt = (logs: unknown[], more: Record<string, unknown> = {}) => ({ from: RELAY, gasUsed: toHex(100_000), effectiveGasPrice: toHex(2_000_000_000), logs, ...more })
  const word = (v: bigint | Hex) => padHex(typeof v === 'bigint' ? toHex(v) : v, { size: 32 })

  it('Safe v1.4.1: the SafeTx hash indexed, the payment in the data', () => {
    expect(feeOf(receipt([{ address: SAFE, topics: [SUCCESS, HASH], data: word(420n) }]), SAFE, HASH)).toEqual({ network: 200_000_000_000_000n, sender: RELAY, refund: 420n })
  })

  it('Safe v1.3.0: both in the data; a failure pays back too; an OP Stack network’s L1 fee added', () => {
    const v130 = { address: SAFE, topics: [FAILURE], data: `${word(HASH)}${word(7n).slice(2)}` }
    expect(feeOf(receipt([v130], { l1Fee: toHex(5n) }), SAFE, HASH)).toEqual({ network: 200_000_000_000_005n, sender: RELAY, refund: 7n })
  })

  it('none where the receipt holds no execution of that SafeTx hash by that Safe, or doesn’t parse', () => {
    expect(feeOf(receipt([{ address: SAFE, topics: [SUCCESS, label('another')], data: word(1n) }]), SAFE, HASH)).toBeNull()
    expect(feeOf(receipt([{ address: BOB, topics: [SUCCESS, HASH], data: word(1n) }]), SAFE, HASH)).toBeNull()
    expect(feeOf(receipt([{ address: SAFE, topics: [toEventSelector('Transfer(address,address,uint256)'), HASH], data: word(1n) }]), SAFE, HASH)).toBeNull()
    expect(feeOf({ ...receipt([]), gasUsed: undefined }, SAFE, HASH)).toBeNull()
    expect(feeOf(null, SAFE, HASH)).toBeNull()
  })
})

describe('the route', () => {
  it('a History row opens the entry’s details under Activity, its network after it where it is another; the catalog opens them', () => {
    const e: ActivityEntry & { chain: number } = { id: '0xabc', kind: 'received', amount: null, party: BOB, at: 0, hash: label('h'), explorer: null, ok: true, chain: 42161 }
    const r = historyRow(e, SAFE, 1)
    expect([r.href, r.external]).toEqual([`#/safe/1/${SAFE}/activity/tx/0xabc/42161`, false])
    expect(historyRow({ ...e, chain: 1 }, SAFE, 1).href).toBe(`#/safe/1/${SAFE}/activity/tx/0xabc`)
    expect(detailPage(1, SAFE, 1, 'e1:2')).toBe(`/safe/1/${SAFE}/activity/tx/e1%3A2`)
    const dev = { owner: YOU } as never
    const at = page(r.href!.slice(1), dev) as { type: unknown; props: Record<string, unknown> }
    expect([at.type, at.props.chain, at.props.on, at.props.id, at.props.safe]).toEqual([ActivityDetail, 1, 42161, '0xabc', SAFE])
    const here = page(detailPage(1, SAFE, 1, 'e1:2'), dev) as { props: Record<string, unknown> }
    expect([here.props.on, here.props.id]).toEqual([1, 'e1:2'])
  })

  it('the explorer is named after its domain', () => {
    expect(['https://etherscan.io/tx/0x1', 'https://sepolia.etherscan.io/tx/0x1', 'https://arbiscan.io/tx/0x1', 'https://sepolia.basescan.org/tx/0x1', null, 'not a url'].map(explorerName)).toEqual([
      'Etherscan',
      'Etherscan',
      'Arbiscan',
      'Basescan',
      null,
      null,
    ])
  })

  it('the play page opens each kind’s details from its row in Activity', () => {
    // the address book's offer has states of its own (details-book.test.ts)
    const kinds = STATES.filter((s) => s.id.startsWith('activity-detail-') && !s.id.startsWith('activity-detail-book'))
    expect(kinds.map((s) => s.id)).toEqual(['received', 'sent', 'swap', 'failed', 'signer'].map((k) => `activity-detail-${k}`))
    for (const s of STATES.filter((x) => x.id.startsWith('activity-detail-'))) expect([s.route.endsWith('/activity'), !!s.seed, !!s.then]).toEqual([true, true, true])
  })
})

/** An element of the view, its function components called; the screen and its foot kept as
 * elements, their own hooks not run. */
interface El {
  tag: string
  props: Record<string, any>
  kids: (El | string)[]
}

function expand(n: any): (El | string)[] {
  if (n == null || typeof n === 'boolean') return []
  if (Array.isArray(n)) return n.flatMap(expand)
  if (typeof n === 'string' || typeof n === 'number') return [String(n)]
  if (n.type === Screen || n.type === ScreenFoot) return [{ tag: n.type === Screen ? 'screen' : 'foot', props: n.props, kids: expand(n.props.children) }]
  if (typeof n.type === 'function') return expand(n.type(n.props))
  return [{ tag: n.type, props: n.props, kids: expand(n.props.children) }]
}

const els = (t: (El | string)[]): El[] => t.flatMap((k) => (typeof k === 'string' ? [] : [k, ...els(k.kids)]))
const text = (t: El | (El | string)[]): string => (Array.isArray(t) ? t : t.kids).map((k) => (typeof k === 'string' ? k : text(k))).join('')
const byId = (t: (El | string)[], id: string) => els(t).filter((e) => e.props['data-testid'] === id)
const one = (t: (El | string)[], id: string) => {
  const got = byId(t, id)
  if (got.length !== 1) throw new Error(`${got.length} × ${id}`)
  return got[0]
}

const SAFE_TX_HASH = label('the SafeTx hash')
const SENT: ActivityEntry = {
  id: SAFE_TX_HASH,
  kind: 'sent',
  amount: { value: parseEther('0.25'), decimals: 18, symbol: 'ETH', token: null },
  party: BOB,
  at: Date.UTC(2026, 11, 16, 13, 34),
  hash: label('the chain tx'),
  explorer: `https://etherscan.io/tx/${label('the chain tx')}`,
  ok: true,
  safeTx: { nonce: 14, hash: SAFE_TX_HASH, signed: [YOU, BOB], threshold: 2, refund: { token: null, label: { symbol: 'ETH', decimals: 18 } } },
}
const PAID_BACK: FeePaid = { network: parseEther('0.0003'), sender: RELAY, refund: parseEther('0.00042') }
const names: Record<string, PartyName> = { [BOB]: { name: 'Bob', from: 'book' }, [SAFE]: { name: 'Team Safe', from: 'account' } }
const view = (o: Partial<Parameters<typeof DetailView>[0]> = {}) =>
  expand(
    DetailView({
      entry: SENT,
      fee: PAID_BACK,
      safe: SAFE,
      on: 1,
      back: `/safe/1/${SAFE}/activity`,
      team: true,
      nameOf: (a) => names[a] ?? null,
      usd: (a) => (a.token === null ? (Number(a.value) / 1e18) * 3200 : null),
      ...o,
    }),
  )

describe('the view', () => {
  it('A: the head, then the facts in three groups, the team’s Details fold last', () => {
    const t = view()
    expect(text(one(t, 'activity-detail-head'))).toBe('Sent−0.25 ETH$800.00 today')
    const groups = els(t).filter((e) => e.props.class === 'tx-facts__group')
    expect(groups.map((g) => els(g.kids).flatMap((e) => (String(e.props['data-testid'] ?? '').startsWith('activity-detail-') && e.props.class?.startsWith('tx-facts__row') ? [e.props['data-testid'].slice(16)] : [])))).toEqual([
      ['status', 'date', 'account', 'network'],
      ['party'],
      ['fee', 'hash'],
      ['nonce', 'safe-tx-hash', 'signed', 'sender'],
    ])
    expect(text(one(t, 'activity-detail-status'))).toBe('StatusConfirmed')
    expect(text(one(t, 'activity-detail-network'))).toBe('NetworkEthereum')
    expect(text(one(t, 'activity-detail-account'))).toContain('Team Safe')
  })

  it('the party whole, one button that copies it; the hash short, copied whole; "View on Etherscan" in a new tab', () => {
    const t = view()
    const party = one(t, 'activity-detail-party')
    expect(text(party).startsWith('ToBob0x')).toBe(true)
    expect(one([party], 'activity-detail-copy-address').props['data-value']).toBe(BOB)
    // a copy by hand of the address's blocks gives its characters without line breaks (#329)
    expect(els(one([party], 'activity-detail-copy-address').kids).filter((e) => e.props.class === 'addr-blocks').map((e) => e.props.onCopy)).toEqual([copyBare])
    expect(one(t, 'activity-detail-copy-hash').props['data-value']).toBe(SENT.hash)
    const link = one(t, 'activity-detail-explorer')
    expect([text(link), link.props.href, link.props.target, link.props.rel]).toEqual(['View on Etherscan', SENT.explorer, '_blank', 'noreferrer noopener'])
  })

  it('the fee: paid back to the relayer by the account, or by the sender; read, unread, and a transfer’s', () => {
    const fee = (o: Partial<Parameters<typeof DetailView>[0]>) => text(one(view(o), 'activity-detail-fee')).slice(DETAIL_TEXTS.fee.length)
    expect(fee({})).toBe('0.00042 ETH · $1.34Paid by this account to the relayer')
    expect(fee({ fee: { ...PAID_BACK, refund: 0n } })).toBe('0.0003 ETH · $0.96Paid by the sender')
    expect(fee({ fee: undefined })).toBe('Reading…')
    expect(fee({ fee: null })).toBe('Couldn’t be read')
    expect(fee({ entry: { ...SENT, safeTx: undefined }, team: false })).toBe('Paid by the sender')
    expect(byId(view({ entry: { ...SENT, safeTx: undefined }, team: false }), 'activity-detail-more')).toEqual([])
  })

  it('the team’s fold: the nonce, the SafeTx hash, 2 of 2 signed and who, who sent it', () => {
    const t = view()
    expect(text(one(t, 'activity-detail-nonce'))).toBe('Safe nonce14')
    expect(one(t, 'activity-detail-copy-safe-tx-hash').props['data-value']).toBe(SAFE_TX_HASH)
    expect(text(one(t, 'activity-detail-signed'))).toMatch(/^Signed by2 of 2 signed.*Bob/)
    expect(text(one(t, 'activity-detail-sender'))).toContain('Sent by')
  })

  it('a failed call: Failed with why, in the head and the status, nothing moved; the relayer’s fee isn’t listed as moved, anything else that did is', () => {
    const t = view({ entry: { ...SENT, kind: 'call', ok: false } })
    expect(byId(t, 'activity-detail-failed')).toHaveLength(2)
    expect(text(one(t, 'activity-detail-why'))).toBe(DETAIL_TEXTS.failedWhy)
    expect(byId(t, 'activity-detail-amount')).toEqual([])
    expect(byId(t, 'activity-detail-moved')).toEqual([])
    expect(text(one(t, 'activity-detail-party')).startsWith('ContractBob')).toBe(true)
    const FEE = { value: parseEther('0.000031'), decimals: 18, symbol: 'ETH', token: null, way: 'out', fee: true } as const
    const failed = (moved: ActivityEntry['moved']) => view({ entry: { ...SENT, kind: 'call', amount: null, ok: false, moved } })
    expect(byId(failed([FEE]), 'activity-detail-moved')).toEqual([])
    const usdc = { value: parseUnits('2', 6), decimals: 6, symbol: 'USDC', token: USDC, way: 'in' } as const
    expect(text(one(failed([FEE, usdc]), 'activity-detail-moved'))).toBe('Also moved+2 USDC')
    // nor is it where the call went through
    expect(byId(view({ entry: { ...SENT, moved: [FEE] } }), 'activity-detail-moved')).toEqual([])
  })

  it('the wallet’s own payment, failed or not: the relayer’s fee it paid stands in the Network fee line, its amount alone, and nowhere else (#346)', () => {
    const FEE = { value: parseEther('0.000031'), decimals: 18, symbol: 'ETH', token: null, way: 'out', fee: true } as const
    const IN_USDC = { value: parseUnits('0.54', 6), decimals: 6, symbol: 'USDC', token: USDC, way: 'out', fee: true } as const
    const own = (ok: boolean, fee: typeof FEE | typeof IN_USDC) => view({ entry: { ...SENT, safeTx: undefined, ok, moved: [fee] }, fee: undefined, team: false })
    for (const ok of [true, false]) {
      expect(text(one(own(ok, FEE), 'activity-detail-fee'))).toBe('Network fee0.000031 ETH · $0.10')
      expect(text(one(own(ok, IN_USDC), 'activity-detail-fee'))).toBe('Network fee0.54 USDC')
      expect(byId(own(ok, FEE), 'activity-detail-moved')).toEqual([])
    }
    // paid in a token that couldn't be read: still paid by the wallet, never "Paid by the sender" (#394)
    const unread = view({ entry: { ...SENT, safeTx: undefined, feeUnread: true }, fee: undefined, team: false })
    expect(text(one(unread, 'activity-detail-fee'))).toBe('Network feePaid by this account. The amount couldn’t be read.')
    const amount = one(own(false, FEE), 'activity-detail-fee-amount')
    expect([amount.props['data-value'], amount.props['data-paid'], amount.props.title]).toEqual([FEE.value.toString(), 'account', '0.000031 ETH'])
  })

  it('who is asked for a name as a signer: a signer change’s signers and those who signed, never a transfer’s other party', () => {
    const nameOf = (a: Address, signs?: boolean) => (a === YOU ? { name: signs ? 'You' : 'Your signer', from: 'account' as const } : (names[a] ?? null))
    const party = (o: Partial<ActivityEntry>) => text(one(view({ nameOf, entry: { ...SENT, party: YOU, ...o } }), 'activity-detail-party'))
    expect(party({}).startsWith('ToYour signer0x')).toBe(true)
    expect(party({ kind: 'call' }).startsWith('ContractYour signer0x')).toBe(true)
    expect(party({ kind: 'signers', change: 'add', amount: null }).startsWith('Signer addedYou0x')).toBe(true)
    expect(text(one(view({ nameOf, entry: { ...SENT, kind: 'signers', change: 'swap', amount: null, party: NEW_SIGNER, replaced: YOU } }), 'activity-detail-replaced')).startsWith('ReplacedYou0x')).toBe(true)
    expect(text(one(view({ nameOf }), 'activity-detail-signed'))).toContain('2 of 2 signedYou0x')
  })

  it('by kind: a swap’s two legs, a signer added and its threshold, what else moved, a batch’s count', () => {
    const usdc = { value: parseUnits('41.86', 6), decimals: 6, symbol: 'USDC', token: USDC }
    const weth = { value: parseEther('0.0278'), decimals: 18, symbol: 'WETH', token: addr('weth') }
    const swap = view({ entry: { ...SENT, kind: 'call', amount: null, swap: { out: usdc, in: weth } } })
    expect([text(one(swap, 'activity-detail-paid')), text(one(swap, 'activity-detail-got'))]).toEqual(['Paid−41.86 USDC', 'Got+0.0278 WETH'])
    expect([text(one(swap, 'activity-detail-amount')), text(one(swap, 'activity-detail-for'))]).toEqual(['−41.86 USDC', 'for 0.0278 WETH'])
    const added = view({ entry: { ...SENT, kind: 'signers', change: 'add', amount: null, party: NEW_SIGNER, threshold: 2 } })
    expect(text(one(added, 'activity-detail-party')).startsWith('Signer added')).toBe(true)
    expect(text(one(added, 'activity-detail-threshold'))).toBe('Threshold2 signatures')
    const moved = view({ entry: { ...SENT, kind: 'call', moved: [{ ...usdc, way: 'in' }] } })
    expect(text(one(moved, 'activity-detail-moved'))).toBe('Also moved+41.86 USDC')
    const batch = view({ entry: { ...SENT, kind: 'batch', calls: 3, amount: null, party: null } })
    expect([text(one(batch, 'activity-detail-calls')), byId(batch, 'activity-detail-party').length]).toEqual(['Calls3', 0])
  })

  it('no explorer link where the network names none', () => {
    expect(byId(view({ entry: { ...SENT, explorer: null } }), 'activity-detail-explorer')).toEqual([])
  })

  it('every class the view uses is one the design copy’s CSS names', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const classes = new Set(
      [view(), view({ entry: { ...SENT, ok: false } })].flatMap((t) => els(t).flatMap((e) => String(e.props.class ?? '').split(/\s+/).filter(Boolean))),
    )
    expect([...classes].filter((c) => !css.includes(`.${c}`))).toEqual([])
  })
})

// Send's screens on a stand-in host (screens/send.tsx through lib/send-port.ts): the list shows
// every row the host gives, on its one network; the form's amount line is G5; the address book
// opens upward over "To", the person's own accounts first, closed by its own button; the review
// keeps the fee (the first data-value of relayer-cost) and "Total at most" in view, the fee's
// recipient and the signing key under Details, Change keeps the fields, and signing is a hold
// (hold-send), A; the summary C with the recipient's name over the address, the fee C, and on
// Ethereum "Send when gas is low" a check box of its own (Q215). Nothing here renders preact in a browser: the components are called as functions,
// their state and effects kept by a small stand-in for preact's hooks, their trees walked.

import { readFileSync } from 'node:fs'
import { type Address, formatEther, getAddress, parseEther } from 'viem'
import { beforeEach, describe, expect, it, vi } from 'vitest'

const H = vi.hoisted(() => ({
  slots: new Map<string, unknown[]>(),
  effects: new Map<string, { deps?: unknown[]; cleanup?: () => void }>(),
  pending: [] as (() => void)[],
  contexts: new Map<unknown, unknown>(),
  owner: '',
  index: 0,
  dirty: false,
  db: null as IDBDatabase | null,
}))

vi.mock('preact/hooks', async (orig) => {
  const slot = <T>(init: () => T): [unknown[], number] => {
    let s = H.slots.get(H.owner)
    if (!s) H.slots.set(H.owner, (s = []))
    const i = H.index++
    if (!(i in s)) s[i] = init()
    return [s, i]
  }
  return {
    ...(await orig<typeof import('preact/hooks')>()),
    useState: (v: unknown) => {
      const [s, i] = slot(() => (typeof v === 'function' ? (v as () => unknown)() : v))
      const set = (x: unknown) => {
        s[i] = typeof x === 'function' ? (x as (p: unknown) => unknown)(s[i]) : x
        H.dirty = true
      }
      return [s[i], set]
    },
    useRef: (v: unknown) => {
      const [s, i] = slot(() => ({ current: v }))
      return s[i]
    },
    useEffect: (f: () => void | (() => void), deps?: unknown[]) => {
      const key = `${H.owner}#${H.index++}`
      const prev = H.effects.get(key)
      if (prev && deps && prev.deps && deps.length === prev.deps.length && deps.every((d, j) => Object.is(d, prev.deps![j]))) return
      H.effects.set(key, { deps, cleanup: prev?.cleanup })
      H.pending.push(() => {
        prev?.cleanup?.()
        const c = f()
        H.effects.set(key, { deps, cleanup: typeof c === 'function' ? c : undefined })
      })
    },
    useLayoutEffect: () => {
      H.index++
    },
    useContext: (ctx: unknown) => H.contexts.get(ctx),
    useId: () => 'id',
    useMemo: (f: () => unknown) => f(),
    useCallback: (f: unknown) => f,
  }
})
vi.mock('../src/wallet-context', () => ({ useWallet: () => ({ env: { db: H.db } }) }))
// no network reads: the warning of a contract on another network finds none
vi.mock('../src/lib/recipients', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipients')>()), contractElsewhere: async () => [] }))

import { putBookEntry } from '../src/lib/recipient-book'
import type { RecipientCheck } from '../src/lib/recipients'
import type { SendFees } from '../src/lib/send-fees'
import { SEND_HOLD } from '../src/lib/send-hold'
import type { ListRow, SendAsk, SendPort, SendReview } from '../src/lib/send-port'
import { OwnAccountsContext } from '../src/screens/recipients'
import { Send } from '../src/screens/send'
import { HoldButton, Screen } from '../src/ui'
import { freshDb } from './helpers'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n && 'props' in n
/** The components drawn in the last render, with their props. */
let drawn: { type: unknown; props: Record<string, unknown> }[] = []

/** `n` drawn: each component called with its own state (by its place in the tree), the screen's
 * frame left out, the context Send gives its own accounts in kept for those under it. */
function expand(n: unknown, parent: string, seen: Map<string, number>): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c, parent, seen) as never)
  if (!isNode(n)) return n
  if (n.type === OwnAccountsContext.Provider) {
    H.contexts.set(OwnAccountsContext, n.props.value)
    return expand(n.props.children, parent, seen)
  }
  if (n.type === Screen) return { type: 'main', props: { ...n.props, 'data-testid': n.props.testid, children: expand(n.props.children, parent, seen) } }
  if (typeof n.type === 'function') {
    const at = `${parent}/${(n.type as { name: string }).name}`
    const k = seen.get(at) ?? 0
    seen.set(at, k + 1)
    const owner = `${at}#${k}`
    const [o, i] = [H.owner, H.index]
    H.owner = owner
    H.index = 0
    drawn.push({ type: n.type, props: n.props })
    const out = (n.type as (p: unknown) => unknown)(n.props)
    H.owner = o
    H.index = i
    return expand(out, owner, new Map())
  }
  return { ...n, props: { ...n.props, children: expand(n.props.children, parent, seen) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const all = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id)
const one = (tree: unknown, id: string) => all(tree, id)[0]

/** Send on `port`, drawn until its state and effects settle; `act` acts on the tree and settles. */
async function open(port: SendPort, token?: Address | null) {
  H.slots.clear()
  H.effects.clear()
  H.pending.length = 0
  H.contexts.clear()
  let tree: unknown
  const settle = async () => {
    for (let quiet = 0, n = 0; quiet < 3 && n < 60; n++) {
      H.dirty = false
      drawn = []
      tree = expand({ type: Send, props: token === undefined ? { port } : { port, token } }, '', new Map())
      const run = H.pending.splice(0)
      run.forEach((f) => f())
      await new Promise((r) => setTimeout(r, 0))
      quiet = H.dirty || run.length ? 0 : quiet + 1
    }
    return tree
  }
  await settle()
  return {
    get tree() {
      return tree
    },
    async act(f: (tree: unknown) => unknown) {
      await f(tree)
      return settle()
    },
  }
}
const type = (tree: unknown, id: string, value: string) => (one(tree, id).props.onInput as (e: unknown) => void)({ target: { value } })
const click = (tree: unknown, id: string) => (one(tree, id).props.onClick as () => void)()
const submit = (tree: unknown) => (find(tree, (n) => n.type === 'form')[0].props.onSubmit as (e: unknown) => Promise<void>)({ preventDefault() {} })
/** The hold button drawn with `testid`, as its component was given it. */
const hold = (testid: string) => drawn.find((c) => c.type === HoldButton && c.props.testid === testid)?.props as { label: string; disabled?: boolean; tone?: string; look?: unknown; onDone: () => void } | undefined

const CHAIN = 84532
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const WALLET = getAddress('0x1111111111111111111111111111111111111111')
const TEAM = getAddress('0x7ea0000000000000000000000000000000000001')
const BOB = getAddress('0xb0b0000000000000000000000000000000000002')
const TO = getAddress('0x2222222222222222222222222222222222222222')
const RECEIVER = getAddress('0xfee0000000000000000000000000000000000003')
const USDC = getAddress('0x036cbd53842c5426634e7929541ec2318f3dcf7e')
const ODD = getAddress('0x0dd0000000000000000000000000000000000004')
const FEE = 362617541722300n

const check = (over: Partial<RecipientCheck> = {}): RecipientCheck => ({ to: TO, lookAlikes: [], firstTime: false, code: false, contract: false, unrecognised: false, ...over })

/** A host on Base Sepolia, sending from SAFE, which holds `rows`; its review gives `review` for
 * what the form asks, or throws `refuse`. */
function port(p: { rows?: ListRow[]; review?: Partial<SendReview>; refuse?: string; sign?: SendPort['sign'] | null; own?: SendPort['own']; canOther?: boolean; quotes?: SendPort['quotes']; chain?: number; fees?: SendPort['fees'] } = {}) {
  const chain = p.chain ?? CHAIN
  const asked: SendAsk[] = []
  const signed: SendReview[] = []
  const host: SendPort = {
    chain,
    safe: SAFE,
    homeChain: chain,
    network: 'Base Sepolia',
    canOther: p.canOther ?? false,
    paths: { home: '/', list: '/send', pick: (c, t) => `/send/pick/${t ?? 'native'}${c !== chain ? `/home/${c}` : ''}` },
    rows: async () => p.rows ?? [{ chain, token: null, symbol: 'ETH', decimals: 18, balance: parseEther('0.42') }],
    token: async (t) => (t === null ? { label: { symbol: 'ETH', decimals: 18 }, balance: parseEther('0.42') } : { label: { symbol: 'USDC', decimals: 6 }, balance: 320_000000n }),
    quotes: p.quotes ?? (async () => null),
    own: p.own ?? { wallet: SAFE, accounts: [] },
    review: async (ask) => {
      asked.push(ask)
      if (p.refuse) throw new Error(p.refuse)
      return { to: ask.to, amount: parseEther(ask.amount), decimals: 18, unit: 'ETH', nonce: 3, fee: { total: FEE, coin: 'ETH', receiver: RECEIVER }, less: false, check: check({ to: ask.to }), listed: [], key: 'A one-time key for nonce 3', ...p.review }
    },
    ...(p.sign === null ? {} : { sign: p.sign ?? (async (r) => void signed.push(r)) }),
    ...(p.fees ? { fees: p.fees } : {}),
  }
  return { host, asked, signed }
}

beforeEach(async () => {
  H.db = (await freshDb()).db
  // the address book's Escape and tap outside listen on the window
  vi.stubGlobal('addEventListener', vi.fn())
  vi.stubGlobal('removeEventListener', vi.fn())
})

describe('Send’s list', () => {
  it('shows every row the host gives, on its one network, in its order, each a token-row link to its form', async () => {
    const rows: ListRow[] = [
      { chain: CHAIN, token: null, symbol: 'ETH', decimals: 18, balance: parseEther('0.42') },
      { chain: CHAIN, token: USDC, symbol: 'USDC', decimals: 6, balance: 320_000000n },
      // a token the screen knows nothing of, and one with nothing held: the host decides
      { chain: CHAIN, token: ODD, symbol: 'ODD', decimals: 0, balance: 0n },
    ]
    const s = await open(port({ rows }).host)
    expect(one(s.tree, 'send-list').props.back).toBe('/')
    const list = one(s.tree, 'send-tokens')
    const links = all(list, 'token-row')
    expect(links.map((l) => l.props.href)).toEqual(['#/send/pick/native', `#/send/pick/${USDC}`, `#/send/pick/${ODD}`])
    expect(all(list, 'send-token').map((r) => r.props['data-chain'])).toEqual([CHAIN, CHAIN, CHAIN])
    expect(links.map((l) => text(l))).toEqual([expect.stringContaining('0.42 ETH'), expect.stringContaining('320 USDC'), expect.stringContaining('0 ODD')])
    // "Another token" only where the host takes it
    expect(one(s.tree, 'send-other')).toBeUndefined()
    expect(one((await open(port({ canOther: true }).host)).tree, 'send-other')).toBeDefined()
  })

  it('where the rows can’t be read: the network’s ETH alone, and why', async () => {
    const { host } = port()
    host.rows = async () => {
      throw new Error('The network didn’t answer')
    }
    const s = await open(host)
    expect(all(s.tree, 'token-row').map((l) => l.props.href)).toEqual(['#/send/pick/native'])
    expect(text(one(s.tree, 'error'))).toContain('The network didn’t answer')
  })
})

describe('Send’s form', () => {
  it('draws the amount’s line G5 under the amount, the network as the host names it, Review in the foot', async () => {
    const s = await open(port().host, null)
    const send = one(s.tree, 'send')
    expect(send.props).toMatchObject({ title: 'Send ETH', back: '/send' })
    const line = one(s.tree, 'send-line')
    expect(line.props.class).toBe('send-line send-line--half-max send-line--tight')
    expect(find(one(s.tree, 'amount-field'), () => true).length).toBeGreaterThan(0)
    // no price on a test network: the slider and "Max" alone
    expect(one(line, 'amount-other')).toBeUndefined()
    expect(text(one(line, 'send-balance'))).toBe('Max: 0.42Balance: 0.42 ETH')
    expect(one(s.tree, 'send-network').props['data-chain']).toBe(CHAIN)
    expect(text(one(s.tree, 'send-network'))).toBe('OnBase Sepolia')
    expect(one(one(s.tree, 'send-form-foot'), 'review')).toBeDefined()
  })

  it('shows the amount in dollars on the line where the network prices the token, with its room', async () => {
    const s = await open(port({ chain: 42161, quotes: async () => ({ usd: { 'coingecko:ethereum': 3214.37 }, pct: null, days: null, hours: null }) }).host, null)
    const line = one(s.tree, 'send-line')
    expect(text(one(line, 'amount-other'))).toBe('≈ $0.00')
    expect(text(find(line, (n) => n.props.class === 'send-line__room')[0])).toBe('≈ $1,350.04')
    expect(one(line, 'unit-switch')).toBeDefined()
  })

  it('sets Max from the balance on the line, and the host’s review is asked for all of it, the amount as typed', async () => {
    const { host, asked } = port()
    const s = await open(host, null)
    await s.act((t) => click(t, 'balance-max'))
    expect(one(s.tree, 'amount-input').props.value).toBe('0.42')
    expect(one(s.tree, 'share-slider').props['data-share']).toBe(100)
    await s.act((t) => type(t, 'to-input', TO))
    await s.act((t) => submit(t))
    expect(asked).toEqual([{ to: TO, amount: '0.42', token: null, max: true, balance: parseEther('0.42') }])
    // typed by hand: the text as it stands, never parsed here, and no longer Max
    await s.act((t) => click(t, 'edit-payment'))
    await s.act((t) => type(t, 'amount-input', '0.1000000000000000001'))
    await s.act((t) => submit(t))
    expect(asked[1]).toMatchObject({ amount: '0.1000000000000000001', max: false })
  })

  it('shows the host’s refusal in its own words, and stays on the form', async () => {
    const s = await open(port({ refuse: 'ETH amounts have at most 18 decimal places.' }).host, null)
    await s.act((t) => type(t, 'to-input', TO))
    await s.act((t) => type(t, 'amount-input', '0.1000000000000000001'))
    await s.act((t) => submit(t))
    expect(text(one(s.tree, 'error'))).toContain('18 decimal')
    expect(one(s.tree, 'amount-input')).toBeDefined()
    expect(one(s.tree, 'send-review')).toBeUndefined()
  })
})

describe('the address book above “To”', () => {
  it('opens upward from its button beside the field, your own accounts first, then the book’s names; its button closes it', async () => {
    await putBookEntry(H.db!, BOB, 'Bob')
    const own = { wallet: WALLET, accounts: [{ chain: CHAIN, address: TEAM, name: 'Team' }, { chain: CHAIN, address: SAFE }] }
    const s = await open(port({ own }).host, null)
    expect(one(s.tree, 'recipient-book')).toBeUndefined()
    await s.act((t) => click(t, 'book-button'))
    const field = find(s.tree, (n) => n.props.class === 'to-field')[0]
    // in the field's row, after the field and its button: the box over the row (design copy, 50)
    expect(kids(field).map((k) => (k as Node).props['data-testid'])).toEqual(['to-input', 'book-button', 'recipient-book'])
    const picks = all(one(field, 'recipient-book'), 'book-pick')
    expect(picks.map((p) => [p.props['data-kind'], p.props['data-address']])).toEqual([
      ['own', WALLET],
      ['own', TEAM],
      ['book', BOB],
    ])
    // no close button in the book: its own button, a cross now, closes it
    expect(one(s.tree, 'book-close')).toBeUndefined()
    expect(one(s.tree, 'book-button').props).toMatchObject({ 'aria-expanded': true, 'data-cross': '' })
    await s.act((t) => click(t, 'book-button'))
    expect(one(s.tree, 'recipient-book')).toBeUndefined()
    // a pick fills "To" and closes it
    await s.act((t) => click(t, 'book-button'))
    await s.act((t) => click(t, 'book-pick'))
    expect(one(s.tree, 'to-input').props.value).toBe(WALLET)
    expect(one(s.tree, 'recipient-book')).toBeUndefined()
  })
})

describe('Send’s review', () => {
  async function reviewed(p: Parameters<typeof port>[0] = {}) {
    const made = port(p)
    const s = await open(made.host, null)
    await s.act((t) => type(t, 'to-input', TO))
    await s.act((t) => type(t, 'amount-input', '0.1'))
    await s.act((t) => submit(t))
    return { s, ...made }
  }

  it('keeps the fee, its first data-value, and "Total at most" under it in view', async () => {
    const { s } = await reviewed()
    expect(text(one(s.tree, 'review-summary'))).toContain('0.1')
    expect(text(one(s.tree, 'review-network'))).toBe('onBase Sepolia')
    const cost = one(s.tree, 'relayer-cost')
    const first = find(cost, (n) => n.props['data-value'] !== undefined)[0]
    expect(first.props['data-value']).toBe(String(FEE))
    expect(first.props.title).toBe(`${formatEther(FEE)} ETH`)
    // "Fee ≤ 0.000363 ETH", the "≤" hidden and "at most" said to a screen reader
    expect(text(cost)).toMatch(/^Fee.*≤at most 0\.000363 ETH$/)
    expect(find(cost, (n) => n.props['aria-hidden'] === 'true').map(text)).toEqual(['≤'])
    expect(text(find(cost, (n) => n.props.class === 'sr-only')[0])).toBe('at most')
    const total = one(s.tree, 'send-total')
    expect(text(total)).toBe('Total at most 0.100363 ETH')
    // neither under Details
    const details = one(s.tree, 'tx-details')
    expect(one(details, 'relayer-cost')).toBeUndefined()
    expect(one(details, 'send-total')).toBeUndefined()
  })

  it('puts the nonce, the exact amount, the fee’s recipient and the key that signs under Details', async () => {
    const { s } = await reviewed()
    const details = one(s.tree, 'tx-details')
    expect(text(one(details, 'tx-nonce'))).toBe('3')
    expect(one(details, 'tx-exact-amount').props['data-value']).toBe(String(parseEther('0.1')))
    expect(one(details, 'fee-receiver').props['data-value']).toBe(RECEIVER)
    expect(text(one(details, 'signing-key'))).toBe('A one-time key for nonce 3')
    expect(text(details)).toContain('Fee recipient')
    expect(text(details)).toContain('Signed with')
  })

  it('signs by a hold (hold-send), A, amber filling it, handing the review to the host', async () => {
    const { s, signed } = await reviewed()
    const h = hold('hold-send')!
    expect(h).toMatchObject({ label: 'Hold to sign and send', disabled: false, look: SEND_HOLD })
    expect(h.tone).toBeUndefined()
    expect(one(one(s.tree, 'send-foot'), 'hold-send')).toBeDefined()
    await s.act(() => h.onDone())
    expect(signed).toHaveLength(1)
    expect(signed[0]).toMatchObject({ to: TO, amount: parseEther('0.1'), nonce: 3 })
  })

  it('after a failed signature: the host’s words, no hold, Change back to a fresh review', async () => {
    const { s } = await reviewed({
      sign: async () => {
        throw new Error('The recipient now has code: pay only an address without code.')
      },
    })
    await s.act(() => hold('hold-send')!.onDone())
    expect(text(one(s.tree, 'error'))).toContain('without code')
    expect(one(s.tree, 'hold-send')).toBeUndefined()
    expect(one(one(s.tree, 'send-foot'), 'edit-payment')).toBeDefined()
  })

  it('Change (edit-payment) leads back to the form, every field as it stood', async () => {
    const { s } = await reviewed()
    expect(text(one(s.tree, 'edit-payment'))).toBe('Change')
    await s.act((t) => click(t, 'edit-payment'))
    expect(one(s.tree, 'send-review')).toBeUndefined()
    expect(one(s.tree, 'amount-input').props.value).toBe('0.1')
    expect(one(s.tree, 'to-input').props.value).toBe(TO)
  })

  it('a look-alike: its warning, and the hold says “anyway”', async () => {
    const alike = { address: getAddress('0x2222222222222222222222222222222222222223'), kind: 'sent' as const, label: 'an earlier recipient', lead: 39, trail: 0, differ: 1 }
    const { s } = await reviewed({ review: { check: check({ to: TO, lookAlikes: [alike] }) } })
    expect(one(s.tree, 'look-alike').props['data-address']).toBe(alike.address)
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign and send anyway', tone: 'danger', look: SEND_HOLD })
  })

  it('a review the hold signs alone (a team Safe’s proposal under its threshold): “Hold to sign”, and “anyway” after a warning', async () => {
    await reviewed({ review: { sends: false } })
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign', look: SEND_HOLD })
    const alike = { address: getAddress('0x2222222222222222222222222222222222222223'), kind: 'sent' as const, label: 'an earlier recipient', lead: 39, trail: 0, differ: 1 }
    await reviewed({ review: { sends: false, check: check({ to: TO, lookAlikes: [alike] }) } })
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign anyway', tone: 'danger' })
  })

  it('a host that can’t sign: the hold off, saying where to sign', async () => {
    const { s } = await reviewed({ sign: null })
    expect(hold('hold-send')).toMatchObject({ label: 'Sign in the wallet', disabled: true })
    expect(one(s.tree, 'hold-send')).toBeDefined()
  })

  it('a token: the fee alone, no total; no fee: said so', async () => {
    const { s } = await reviewed({ review: { token: USDC, decimals: 6, unit: 'USDC', amount: 1_000000n } })
    expect(one(s.tree, 'relayer-cost')).toBeDefined()
    expect(one(s.tree, 'send-total')).toBeUndefined()
    const free = await reviewed({ review: { fee: null } })
    expect(text(one(free.s.tree, 'relayer-cost'))).toBe('No fee.')
    expect(one(free.s.tree, 'send-total')).toBeUndefined()
    expect(one(free.s.tree, 'fee-receiver')).toBeUndefined()
  })

  it('Max, less the fee, where the host took the fee out of the amount', async () => {
    const { s } = await reviewed({ review: { less: true } })
    expect(text(one(s.tree, 'send-max-less'))).toBe('Max, less the fee.')
  })

  it('the summary on its dusk band, the fee on one line over the total in bold, the hold A: the design copy’s rules (Q215)', async () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    // a rule of its own, after another rule or its comment, never a selector in a list
    const rule = (sel: string) => {
      const m = new RegExp(`(?:\\}\\n\\n|\\*/\\n)${sel.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')} \\{([^}]*)\\}`).exec(css)
      expect(m, sel).not.toBeNull()
      return m![1].trim()
    }
    expect(tokens).toContain('--tint-dusk:')
    expect(rule('.review-summary')).toContain('background: var(--tint-dusk);')
    expect(rule('.review-summary .poster__figure:not(.poster__figure--longer)')).toBe('font-size: var(--text-poster-long);')
    expect(rule('.review-fee__line')).toContain('color: var(--text-muted);')
    expect(rule('.review-fee__total')).toContain('font-weight: var(--weight-bold);')
    // the review's parts 8 px apart over the app's panels' 12, an empty part taking no room
    expect(rule('.panel.send-review')).toContain('gap: var(--space-2);')
    expect(rule('.send-review > div:empty')).toBe('display: none;')
    // the other looks are gone
    for (const gone of ['.review-summary--', '.review-fee--', '.review-fee__row', '.fee-choice__line']) expect(css, gone).not.toContain(gone)
    const quotes = async () => ({ usd: { 'coingecko:ethereum': 3000 }, pct: null, days: null, hours: null })
    const { s } = await reviewed({ chain: 1, quotes })
    const summary = one(s.tree, 'review-summary')
    expect(summary.props.class).toBe('tx-summary tx-summary--lead review-summary stratum--bleed')
    expect(summary.props['data-look']).toBeUndefined()
    const fee = one(s.tree, 'review-fee')
    expect(fee.props.class).toBe('review-fee')
    expect(one(fee, 'relayer-cost').props.class).toBe('review-fee__line')
    expect(text(one(fee, 'fee-usd'))).toBe('$1.09')
    expect(one(fee, 'send-total').props.class).toBe('review-fee__total')
    expect(text(one(s.tree, 'send-total'))).toBe('Total at most 0.100363 ETH')
    expect(hold('hold-send')).toMatchObject({ look: SEND_HOLD })
  })

  it('the recipient’s name over the address in the summary, as “To” showed it; no line under it saying so again', async () => {
    await putBookEntry(H.db!, TO, 'Bob')
    const known = { address: TO, kind: 'book' as const, label: '“Bob” in your address book' }
    const { s } = await reviewed({ review: { check: check({ to: TO, known }) } })
    const summary = one(s.tree, 'review-summary')
    const name = one(summary, 'review-name')
    expect([text(name), name.props['data-kind'], name.props.class]).toEqual(['Bob', 'book', 'to-recipient__name'])
    // over the address, beside the picture
    const main = find(summary, (n) => n.props.class === 'to-recipient__main')[0]
    expect(kids(main).map((k) => (k as Node).props['data-testid'] ?? (k as Node).props.class)).toEqual(['review-name', 'addr-blocks'])
    expect(one(s.tree, 'recipient-known')).toBeUndefined()
    // a name the records don't give (no address book entry now): no name, and the checks' own line stays
    H.db = (await freshDb()).db
    const own = { address: TO, kind: 'own' as const, label: 'your Winterlock signer contract' }
    const other = await reviewed({ review: { check: check({ to: TO, known: own }) } })
    expect(one(other.s.tree, 'review-name')).toBeUndefined()
    expect(text(one(other.s.tree, 'recipient-known'))).toBe('This address is your Winterlock signer contract.')
  })
})

describe('Send’s fee options (a design option)', () => {
  // each speed's fee, a tip step and the fee when gas is low, as a host would give them
  const FEES: SendFees = {
    speeds: { low: { total: 200000000000000n, wait: 300 }, normal: { total: FEE, wait: 60 }, high: { total: 500000000000000n, wait: 15 } },
    tip: { gwei: 0.5, total: 50000000000000n, most: 2 },
    lowGas: { total: 100000000000000n },
  }
  async function reviewed(p: Parameters<typeof port>[0] = {}) {
    const made = port(p)
    const s = await open(made.host, null)
    await s.act((t) => type(t, 'to-input', TO))
    await s.act((t) => type(t, 'amount-input', '0.1'))
    await s.act((t) => submit(t))
    return { s, ...made }
  }
  const feeShown = (tree: unknown) => find(one(tree, 'relayer-cost'), (n) => n.props['data-value'] !== undefined)[0].props['data-value']
  const pick = (tree: unknown, id: string) => (one(tree, id).props.onChange as () => void)()

  it('hidden where the host gives none: no fold, the review’s fee as it was', async () => {
    const { s } = await reviewed()
    expect(one(s.tree, 'fee-options')).toBeUndefined()
    expect(feeShown(s.tree)).toBe(String(FEE))
    const none = await reviewed({ fees: async () => null })
    expect(one(none.s.tree, 'fee-options')).toBeUndefined()
    const failed = await reviewed({ fees: async () => Promise.reject(new Error('no quote')) })
    expect(one(failed.s.tree, 'fee-options')).toBeUndefined()
    expect(text(one(failed.s.tree, 'send-total'))).toBe('Total at most 0.100363 ETH')
  })

  it('a quiet fold under the fee, closed, Normal chosen; each speed its fee and rough wait, the dollars where there are prices', async () => {
    const { s } = await reviewed({ chain: 1, fees: async () => FEES, quotes: async () => ({ usd: { 'coingecko:ethereum': 3000 }, pct: null, days: null, hours: null }) })
    const fold = one(s.tree, 'fee-options')
    expect(fold.type).toBe('details')
    expect(fold.props.open).toBeUndefined()
    expect(fold.props.class).toBe('disclosure fee-options')
    expect(text(find(fold, (n) => n.type === 'summary')[0])).toBe('Fee options: Normal')
    expect(one(s.tree, 'fee-speed-normal').props.checked).toBe(true)
    const rows = find(fold, (n) => n.props.class === 'choice fee-choice')
    expect(rows.map((r) => text(r))).toEqual(['Lowabout 5 min0.0002 ETH$0.60', 'Normalabout 1 min0.000363 ETH$1.09', 'Highabout 15 s0.0005 ETH$1.50'])
    // when gas is low is no longer in the fold
    expect(one(fold, 'fee-low-gas')).toBeUndefined()
    // after the fee, its total and "Send when gas is low", before Details
    const panel = one(s.tree, 'send-review')
    const order = find(panel, (n) => ['relayer-cost', 'send-total', 'fee-low-gas-part', 'fee-options', 'tx-details'].includes(n.props['data-testid'] as string)).map((n) => n.props['data-testid'])
    expect(order).toEqual(['relayer-cost', 'send-total', 'fee-low-gas-part', 'fee-options', 'tx-details'])
  })

  it('the fee line and “Total at most” follow the speed and the tip', async () => {
    const { s } = await reviewed({ fees: async () => FEES })
    await s.act((t) => pick(t, 'fee-speed-high'))
    expect(feeShown(s.tree)).toBe('500000000000000')
    expect(text(one(s.tree, 'send-total'))).toBe('Total at most 0.1005 ETH')
    expect(one(s.tree, 'fee-tip-less').props.disabled).toBe(true)
    await s.act((t) => click(t, 'fee-tip-more'))
    await s.act((t) => click(t, 'fee-tip-more'))
    expect(feeShown(s.tree)).toBe('600000000000000')
    expect(text(one(s.tree, 'send-total'))).toBe('Total at most 0.1006 ETH')
    expect(find(one(s.tree, 'fee-tip'), (n) => n.type === 'small').map(text)).toEqual(['+1 gwei to the priority fee', 'Fee at most 0.0006 ETH'])
    expect(one(s.tree, 'fee-tip-total')).toBeDefined()
    expect(text(find(one(s.tree, 'fee-options'), (n) => n.type === 'summary')[0])).toBe('Fee options: High, +1 gwei tip')
    // the host's most steps
    expect(one(s.tree, 'fee-tip-more').props.disabled).toBe(true)
    await s.act((t) => click(t, 'fee-tip-less'))
    await s.act((t) => pick(t, 'fee-speed-low'))
    expect(feeShown(s.tree)).toBe('250000000000000')
    expect(text(one(s.tree, 'send-total'))).toBe('Total at most 0.10025 ETH')
  })

  it('what is signed stays the review: its own fee, whatever is chosen', async () => {
    const { s, signed } = await reviewed({ fees: async () => FEES })
    await s.act((t) => pick(t, 'fee-speed-high'))
    await s.act(() => hold('hold-send')!.onDone())
    expect(signed[0].fee!.total).toBe(FEE)
  })

  it('Change, then Review again: Normal and no tip once more', async () => {
    const { s } = await reviewed({ fees: async () => FEES })
    await s.act((t) => pick(t, 'fee-speed-high'))
    await s.act((t) => click(t, 'fee-tip-more'))
    await s.act((t) => click(t, 'edit-payment'))
    await s.act((t) => submit(t))
    expect(one(s.tree, 'fee-speed-normal').props.checked).toBe(true)
    expect(one(s.tree, 'fee-tip').props['data-tips']).toBe(0)
    expect(feeShown(s.tree)).toBe(String(FEE))
  })

  it('Change, then Review again: “Send when gas is low” unchecked once more', async () => {
    const { s } = await reviewed({ chain: 1, fees: async () => FEES })
    await s.act((t) => pick(t, 'fee-low-gas'))
    expect(one(s.tree, 'fee-low-gas').props.checked).toBe(true)
    await s.act((t) => click(t, 'edit-payment'))
    await s.act((t) => submit(t))
    expect(one(s.tree, 'fee-low-gas').props.checked).toBe(false)
    expect(one(s.tree, 'fee-low-gas-body')).toBeUndefined()
    expect(feeShown(s.tree)).toBe(String(FEE))
  })

  it('sending when gas is low on Ethereum only: a check box of its own on one line; checked, one sentence under it, the fee and total its own', async () => {
    const { s } = await reviewed({ chain: 1, fees: async () => FEES })
    const part = one(s.tree, 'fee-low-gas-part')
    expect(part.props.class).toBe('fee-low-gas')
    const box = one(part, 'fee-low-gas')
    expect([box.type, box.props.type, box.props.checked]).toEqual(['input', 'checkbox', false])
    const label = find(part, (n) => n.type === 'label')[0]
    expect([label.props.class, text(label)]).toEqual(['choice fee-low-gas__choice', 'Send when gas is low'])
    // no chevron: not a fold, and nothing under it until it is checked
    expect(find(part, (n) => n.type === 'details' || n.type === 'summary')).toEqual([])
    expect(one(s.tree, 'fee-low-gas-body')).toBeUndefined()
    await s.act((t) => click(t, 'fee-tip-more'))
    await s.act((t) => pick(t, 'fee-low-gas'))
    expect(one(s.tree, 'fee-low-gas').props.checked).toBe(true)
    // its note in place of the window, the estimate and the note (Q229): the relayer stops trying
    // after 7 days, but the signed payment has no end date until a cancellation uses its nonce
    const body = one(s.tree, 'fee-low-gas-body')
    expect([body.type, body.props.class, text(body)]).toEqual(['p', 'fee-low-gas__body', 'It waits until gas is low, for up to 7 days. The signed payment has no end date: anyone can still send it until you cancel it, which costs a fee.'])
    // the window's fee, no tip; the fold says so, no speed chosen and the tip off there
    expect(feeShown(s.tree)).toBe('100000000000000')
    expect(text(one(s.tree, 'send-total'))).toBe('Total at most 0.1001 ETH')
    expect(one(s.tree, 'fee-tip-more').props.disabled).toBe(true)
    expect(one(s.tree, 'fee-tip-less').props.disabled).toBe(true)
    expect(one(s.tree, 'fee-options').props['data-choice']).toBe('lowGas')
    expect(text(find(one(s.tree, 'fee-options'), (n) => n.type === 'summary')[0])).toBe('Fee options: When gas is low')
    expect(['low', 'normal', 'high'].map((sp) => one(s.tree, `fee-speed-${sp}`).props.checked)).toEqual([false, false, false])
    // unchecked: back to the speed and tip as they stood
    await s.act((t) => pick(t, 'fee-low-gas'))
    expect(one(s.tree, 'fee-low-gas-body')).toBeUndefined()
    expect(feeShown(s.tree)).toBe(String(FEE + 50000000000000n))
    expect(one(s.tree, 'fee-speed-normal').props.checked).toBe(true)
    // checked again, then a speed chosen: sent at once at that speed, the box unchecked
    await s.act((t) => pick(t, 'fee-low-gas'))
    await s.act((t) => pick(t, 'fee-speed-high'))
    expect(one(s.tree, 'fee-low-gas').props.checked).toBe(false)
    expect(feeShown(s.tree)).toBe('550000000000000')
    for (const chain of [42161, 8453, CHAIN]) {
      const l2 = await reviewed({ chain, fees: async () => FEES })
      expect(one(l2.s.tree, 'fee-options')).toBeDefined()
      expect(one(l2.s.tree, 'fee-low-gas-part')).toBeUndefined()
      expect(one(l2.s.tree, 'fee-low-gas')).toBeUndefined()
    }
  })

  it('checked or unchecked, the fee in its coin and its dollars each marked anew; never as a review opens, nor on Arbitrum One (Q229)', async () => {
    const quotes = async () => ({ usd: { 'coingecko:ethereum': 3000 }, pct: null, days: null, hours: null })
    const { s } = await reviewed({ chain: 1, fees: async () => FEES, quotes })
    const marks = () => ['fee-mark-coin', 'fee-mark-usd'].map((id) => one(s.tree, id) as (Node & { key?: string }) | undefined)
    expect(marks()).toEqual([undefined, undefined])
    await s.act((t) => pick(t, 'fee-low-gas'))
    const [coin, usd] = marks()
    expect([coin!.props.class, usd!.props.class]).toEqual(['mark-updated', 'mark-updated'])
    // the marks hold the figures alone: the fee in ETH in the line, the dollars inside .fee-usd
    expect(text(coin)).toBe('0.0001 ETH')
    expect(text(usd)).toBe('$0.30')
    expect(one(one(s.tree, 'fee-usd'), 'fee-mark-usd')).toBe(usd)
    // the total isn't marked
    expect(find(one(s.tree, 'send-total'), (n) => n.props.class === 'mark-updated')).toEqual([])
    // unchecked: marked again, a new key each, so the marker draws anew
    await s.act((t) => pick(t, 'fee-low-gas'))
    const [coin2, usd2] = marks()
    expect([coin2!.key, usd2!.key]).toEqual(['coin-2', 'usd-2'])
    expect(coin!.key).toBe('coin-1')
    // a speed chosen in the fold: no new mark
    await s.act((t) => pick(t, 'fee-speed-high'))
    expect(marks().map((m) => m!.key)).toEqual(['coin-2', 'usd-2'])
    // Change, then Review again: unmarked
    await s.act((t) => click(t, 'edit-payment'))
    await s.act((t) => submit(t))
    expect(marks()).toEqual([undefined, undefined])
  })

  it('the design copy: the check box on one line, level with its words, regular, its sentence in line with them (Q215, Q229)', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    // a rule of its own, after another rule or its comment, never a selector in a list
    const rule = (sel: string) => {
      const m = new RegExp(`(?:\\}\\n\\n|\\*/\\n)${sel.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')} \\{([^}]*)\\}`).exec(css)
      expect(m, sel).not.toBeNull()
      return m![1].trim()
    }
    expect(rule('.fee-low-gas__choice')).toBe('align-items: center;\n  font-weight: var(--weight-regular);\n  white-space: nowrap;')
    // the box the standard check of a choice, 20 px
    expect(rule('.choice > input')).toContain('width: var(--space-5);\n  height: var(--space-5);')
    expect(rule('.fee-low-gas__body')).toContain('padding-inline-start: calc(var(--space-5) + var(--space-3));')
    expect(rule('.fee-low-gas__body')).toContain('color: var(--text-muted);')
    expect(css).not.toContain('.fee-low-gas__note')
    expect(rule('.send-review .fee-low-gas__choice')).toBe('margin-block: calc(-1 * var(--space-2));')
    expect(rule('.send-review > .review-folds')).toBe('margin-block: calc(-1 * var(--space-2));')
    // the marker: a stroke of --marker behind the figure, drawn in and faded once in
    // --duration-marker, the figure in the main ink meanwhile; nothing with reduced motion
    expect(rule('.mark-updated')).toContain('animation: mark-updated-ink var(--duration-marker) var(--ease);')
    expect(rule('.mark-updated::before')).toContain('background: var(--marker);')
    expect(rule('.mark-updated::before')).toContain('animation: mark-updated var(--duration-marker) var(--ease);')
    expect(css).toContain('@media (prefers-reduced-motion: reduce) {\n  .mark-updated {\n    animation: none;\n  }\n\n  .mark-updated::before {\n    content: none;\n  }\n}')
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    expect(tokens).toContain('--marker: color-mix(in srgb, var(--state-amber) 40%, transparent);')
    expect(tokens).toContain('--duration-marker: 900ms;')
  })

  it('a fee in USDC: the speeds in USDC, no dollars; no fee: no options', async () => {
    const usdc = await reviewed({ fees: async () => ({ ...FEES, speeds: { low: { total: 600000n, wait: 300 }, normal: { total: 1_000000n, wait: 60 }, high: { total: 1_500000n, wait: 15 } } }), quotes: async () => ({ usd: { 'coingecko:ethereum': 3000 }, pct: null, days: null, hours: null }), review: { token: USDC, decimals: 6, unit: 'USDC', amount: 1_000000n, fee: { total: 1_000000n, coin: 'USDC', receiver: RECEIVER } } })
    const rows = find(one(usdc.s.tree, 'fee-options'), (n) => n.props.class === 'choice fee-choice')
    expect(text(rows[2])).toBe('Highabout 15 s1.5 USDC')
    const free = await reviewed({ fees: async () => FEES, review: { fee: null } })
    expect(one(free.s.tree, 'fee-options')).toBeUndefined()
  })
})

describe('Send from the person’s own account, where the host offers it (SendPort.ownAfter)', () => {
  /** A host whose relayer refuses the review (`away`), and which reviews for the own account:
   * no fee, and the hold only signs. */
  function ownHost(away: boolean) {
    const made = port()
    const refusal = new Error('The relayer doesn’t take payments on Base Sepolia right now.')
    const review = made.host.review
    made.host.review = async (ask, step) => {
      if (ask.own) {
        made.asked.push(ask)
        return { to: ask.to, amount: parseEther(ask.amount), decimals: 18, unit: 'ETH', nonce: 3, fee: null, less: false, check: check({ to: ask.to }), listed: [], own: true, sends: false }
      }
      if (away) {
        made.asked.push(ask)
        throw refusal
      }
      return review(ask, step)
    }
    made.host.ownAfter = (e?: unknown) => e === undefined || e === refusal
    return made
  }
  async function filled(made: ReturnType<typeof port>) {
    const s = await open(made.host, null)
    await s.act((t) => type(t, 'to-input', TO))
    await s.act((t) => type(t, 'amount-input', '0.1'))
    await s.act((t) => submit(t))
    return s
  }

  it('a host without it: no offer after a refusal, no choice on the review', async () => {
    const s = await filled(port({ refuse: 'The relayer doesn’t take payments on Base Sepolia right now.' }))
    expect(one(s.tree, 'own-offer')).toBeUndefined()
    const r = await filled(port())
    expect(one(r.tree, 'own-choose')).toBeUndefined()
    expect(one(r.tree, 'own-back')).toBeUndefined()
  })

  it('after the relayer’s refusal: its words, and under them the way to a review for the own account, never by itself', async () => {
    const made = ownHost(true)
    const s = await filled(made)
    expect(text(one(s.tree, 'error'))).toContain('doesn’t take payments')
    expect(made.asked).toHaveLength(1)
    expect(made.asked[0].own).toBeUndefined()
    const offer = one(s.tree, 'own-offer')
    expect(text(offer)).toContain('You can send it from an ordinary account of your own instead: your wallet then signs it without a relayer’s fee, and that account pays the network fee.')
    expect(text(one(offer, 'own-offer-review'))).toBe('Send it from my own account')
    await s.act((t) => click(t, 'own-offer-review'))
    expect(made.asked).toHaveLength(2)
    expect(made.asked[1]).toMatchObject({ to: TO, amount: '0.1', token: null, own: true })
    // the review of it: no fee from the wallet, and the hold only signs
    expect(one(s.tree, 'send-review')).toBeDefined()
    expect(one(s.tree, 'error')).toBeUndefined()
    const cost = one(s.tree, 'relayer-cost')
    expect(cost.props['data-own']).toBe('true')
    expect(text(cost)).toBe('No fee from your wallet. An ordinary account of yours sends it and pays the network fee.')
    expect(one(s.tree, 'send-total')).toBeUndefined()
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign', disabled: false })
    await s.act(() => hold('hold-send')!.onDone())
    expect(made.signed).toHaveLength(1)
    expect(made.signed[0]).toMatchObject({ own: true, fee: null, to: TO })
  })

  it('a refusal that the own account doesn’t get around: no offer', async () => {
    const made = ownHost(false)
    made.host.review = async () => {
      throw new Error('Enter a positive amount within your Safe balance.')
    }
    const s = await filled(made)
    expect(text(one(s.tree, 'error'))).toContain('positive amount')
    expect(one(s.tree, 'own-offer')).toBeUndefined()
  })

  it('on a review with the relayer’s fee: a quiet choice under the fee, which reviews afresh for the own account, and the way back', async () => {
    const made = ownHost(false)
    const s = await filled(made)
    expect(text(one(s.tree, 'relayer-cost'))).toMatch(/^Fee/)
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign and send' })
    const choose = one(s.tree, 'own-choose')
    expect(text(choose)).toBe('Pay the network fee from my own account')
    expect(choose.props.class).toBe('btn btn--quiet')
    await s.act((t) => click(t, 'own-choose'))
    expect(made.asked.at(-1)).toMatchObject({ own: true, amount: '0.1' })
    expect(one(s.tree, 'relayer-cost').props['data-own']).toBe('true')
    expect(one(s.tree, 'own-choose')).toBeUndefined()
    expect(text(one(s.tree, 'own-back'))).toBe('Let the relayer send it')
    await s.act((t) => click(t, 'own-back'))
    expect(made.asked.at(-1)?.own).toBeUndefined()
    expect(text(one(s.tree, 'relayer-cost'))).toMatch(/^Fee/)
    expect(hold('hold-send')).toMatchObject({ label: 'Hold to sign and send' })
    // nothing was signed on the way
    expect(made.signed).toHaveLength(0)
  })

  it('after a failed signature: no choice of route either, Change alone', async () => {
    const made = ownHost(false)
    made.host.sign = async () => {
      throw new Error('The Safe nonce changed. Review the payment again.')
    }
    const s = await filled(made)
    expect(one(s.tree, 'own-choose')).toBeDefined()
    await s.act(() => hold('hold-send')!.onDone())
    expect(text(one(s.tree, 'error'))).toContain('nonce changed')
    expect(one(s.tree, 'own-choose')).toBeUndefined()
    expect(one(s.tree, 'hold-send')).toBeUndefined()
    expect(one(s.tree, 'edit-payment')).toBeDefined()
  })

  it('Change leads back to the form without the offer', async () => {
    const made = ownHost(true)
    const s = await filled(made)
    await s.act((t) => click(t, 'own-offer-review'))
    await s.act((t) => click(t, 'edit-payment'))
    expect(one(s.tree, 'amount-input')).toBeDefined()
    expect(one(s.tree, 'own-offer')).toBeUndefined()
  })
})

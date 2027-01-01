// "Send it yourself" on the pending screen (screens/own-send.tsx, screens/wallet-send.tsx) and what
// the wallet hands out for it (lib/own-send.ts): in a build with a relayer, a transaction that
// waits can go out from the person's own account. Its bytes show only after the wallet's checks
// (lib/flat-owner.ts, ownSendCall), nothing here sends or signs a payment, and a cancellation for
// the own account asks no relayer. Nothing renders preact: the screens are called as functions, as
// in wallet-send-pending.test.ts.

import { type Hex, getAddress, parseEther, zeroAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'

const hooks = vi.hoisted(() => ({ effects: [] as (() => void | (() => void))[], n: 0, seed: new Map<number, unknown>(), sets: [] as [number, unknown][] }))
const { ENV, LOCAL } = vi.hoisted(() => ({ ENV: { db: {} as IDBDatabase, core: {} }, LOCAL: { chain: 84532 } }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const i = hooks.n++
    return [hooks.seed.has(i) ? hooks.seed.get(i) : typeof v === 'function' ? (v as () => unknown)() : v, (x: unknown) => { hooks.sets.push([i, x]) }]
  },
  useEffect: (f: () => void | (() => void)) => { hooks.effects.push(f) },
  useLayoutEffect: () => {},
  useRef: (v: unknown) => ({ current: v }),
  useContext: () => undefined,
  useId: () => 'id',
}))
vi.mock('../src/wallet-context', () => ({ useWallet: () => ({ env: ENV }) }))
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: vi.fn(async () => LOCAL),
  resolveFlatPayment: vi.fn(),
  resumeFlatPayment: vi.fn(),
  cancelPendingFlat: vi.fn(),
  signOwnCancel: vi.fn(),
  ownSendCall: vi.fn(),
  noteOwnTransaction: vi.fn(),
  flatPayment: vi.fn(),
  readFlat: vi.fn(),
  readPendingFlat: vi.fn(),
  checkPhoneVote: vi.fn(async () => {}),
}))
vi.mock('../src/lib/flat-relay', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-relay')>()),
  quoteFlat: vi.fn(),
}))

import { NOT_THIS_PAYMENT, cancelPendingFlat, noteOwnTransaction, ownSendCall, readFlat, readPendingFlat, resolveFlatPayment, resumeFlatPayment, signOwnCancel } from '../src/lib/flat-owner'
import { quoteFlat } from '../src/lib/flat-relay'
import { OWN_TEXTS, callJson, relayerConfigured, sendPage, sendPageLink } from '../src/lib/own-send'
import { OwnSend, type OwnSendOf, OwnSentHash } from '../src/screens/own-send'
import { OWN_FEE, type PendingTransfer, WalletSend } from '../src/screens/wallet-send'
import { Screen } from '../src/ui'

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x000000000000000000000000000000000000dEaD')
const FEE_ACCOUNT = getAddress('0x00000000000000000000000000000000000fee01')
const HASH = `0x${'ab'.repeat(32)}` as Hex
const FEE = 362617541722300n
const DATA = `0x6a761202${'11'.repeat(200)}` as Hex
const RELAY = 'http://127.0.0.1:8547'

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Screen) return { type: 'main', props: { ...n.props, children: expand(n.props.children) } }
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const one = (tree: unknown, id: string) => find(tree, (n) => n.props['data-testid'] === id)[0]
/** The first node with `id`, its parts not called: a component's own props are there. */
const part = (n: unknown, id: string): Node | undefined => {
  if (Array.isArray(n)) return n.map((c) => part(c, id)).find(Boolean)
  if (!isNode(n)) return
  if (n.props.testid === id || n.props['data-testid'] === id) return n
  return part(n.props.children, id)
}
const partOf = (n: unknown, type: unknown): Node | undefined => {
  if (Array.isArray(n)) return n.map((c) => partOf(c, type)).find(Boolean)
  if (!isNode(n)) return
  return n.type === type ? n : partOf(n.props.children, type)
}

/** useAction's states come first in a component (ui.tsx): step, error, busy, started, ctl. */
const ACTION_STATES = 5
/** The hash typed into the fold's field: after the fold's action and its call, and the field's own action. */
const SENT_STATE = ACTION_STATES + 1 + ACTION_STATES
const flush = () => new Promise((r) => setTimeout(r, 0))

beforeEach(() => {
  hooks.seed.clear()
  hooks.sets.length = 0
  hooks.effects.length = 0
  hooks.n = 0
  vi.mocked(ownSendCall).mockReset()
  vi.mocked(noteOwnTransaction).mockReset()
  vi.mocked(resolveFlatPayment).mockReset()
  vi.mocked(signOwnCancel).mockReset()
  vi.mocked(cancelPendingFlat).mockReset()
  vi.mocked(resumeFlatPayment).mockReset()
  vi.mocked(quoteFlat).mockReset()
  vi.mocked(readFlat).mockReset()
  vi.mocked(readPendingFlat).mockReset()
})
afterEach(() => {
  vi.unstubAllEnvs()
})

describe('what the wallet hands out', () => {
  const call = { chain: 84532, to: SAFE.toLowerCase() as typeof SAFE, data: DATA }

  it('is the call as text: chain id, target, a value of 0 and the data', () => {
    expect(JSON.parse(callJson(call))).toEqual({ chainId: 84532, to: SAFE, value: '0', data: DATA })
  })

  it('links to the sending page with the call in the fragment, which no server sees', () => {
    const link = sendPageLink('https://example.org/send/', call)
    expect(link).toBe(`https://example.org/send/#c=84532&to=${SAFE}&data=${DATA}`)
    const u = new URL(link)
    expect(u.search).toBe('')
    expect(u.pathname).toBe('/send/')
  })

  it('takes the sending page from the build: https, or this machine in development, and nothing else', () => {
    expect(sendPage(undefined)).toBeUndefined()
    expect(sendPage('')).toBeUndefined()
    expect(sendPage('https://example.org/send/')).toBe('https://example.org/send/')
    expect(sendPage('http://127.0.0.1:8080/send/')).toBe('http://127.0.0.1:8080/send/')
    for (const bad of ['http://example.org/send/', 'https://user:pw@example.org/send/', 'https://example.org/send/?x=1', 'https://example.org/send/#c=1', 'javascript:alert(1)', 'not a url'])
      expect(sendPage(bad)).toBeUndefined()
  })

  it('knows a build with a relayer from one without', () => {
    expect(relayerConfigured()).toBe(false)
    vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
    expect(relayerConfigured()).toBe(true)
    // a setting that is no relayer's address counts as none, and never throws on a screen
    vi.stubEnv('VITE_FLAT_RELAYER', 'https://example.org/')
    expect(relayerConfigured()).toBe(false)
  })
})

describe('the fold "Send it yourself"', () => {
  const own: OwnSendOf = { hash: HASH, nonce: 3n, total: 0n, receiver: zeroAddress }
  const relayed: OwnSendOf = { hash: HASH, nonce: 3n, total: FEE, receiver: FEE_ACCOUNT }
  const draw = (pending: OwnSendOf, more: Partial<Parameters<typeof OwnSend>[0]> = {}) => {
    hooks.n = 0
    return expand(OwnSend({ env: ENV as never, pending, what: 'payment', open: false, disabled: false, ...more }))
  }

  it('says what a payment signed for the own account is, and shows no bytes before the checks', () => {
    const tree = draw(own, { open: true })
    expect(one(tree, 'own-send').props).toMatchObject({ open: true, 'data-relayed': 'false' })
    expect(text(one(tree, 'own-send-what'))).toBe(OWN_TEXTS.signedOwn('payment'))
    expect(one(tree, 'own-send-fee')).toBeUndefined()
    expect(text(one(tree, 'own-send-prepare'))).toBe(OWN_TEXTS.prepare)
    expect(one(tree, 'own-send-call')).toBeUndefined()
    expect(text(tree)).not.toContain('0x6a761202')
  })

  it('says that a payment signed for the relayer still pays its fee, and how much at most', () => {
    const tree = draw(relayed)
    expect(one(tree, 'own-send').props).toMatchObject({ open: false, 'data-relayed': 'true' })
    expect(text(one(tree, 'own-send-what'))).toBe(OWN_TEXTS.signedRelayer('payment'))
    expect(text(one(tree, 'own-send-fee'))).toBe('Your wallet still pays the fee it signed, up to 0.000363 ETH to the fee recipient above, whoever sends it.')
  })

  it('asks the wallet for the bytes only at the button, and for this transaction', async () => {
    vi.mocked(ownSendCall).mockResolvedValue({ chain: 84532, to: SAFE, data: DATA, hash: HASH })
    const tree = draw(own)
    expect(ownSendCall).not.toHaveBeenCalled()
    ;(one(tree, 'own-send-prepare').props.onClick as () => void)()
    await flush()
    expect(ownSendCall).toHaveBeenCalledOnce()
    expect(vi.mocked(ownSendCall).mock.calls[0].slice(0, 3)).toEqual([ENV, LOCAL, HASH])
    // the fold's own state takes the call
    expect(hooks.sets).toContainEqual([ACTION_STATES, { chain: 84532, to: SAFE, data: DATA, hash: HASH }])
  })

  it('does nothing while the screen is busy', () => {
    const tree = draw(own, { disabled: true })
    expect(one(tree, 'own-send-prepare').props.disabled).toBe(true)
    ;(one(tree, 'own-send-prepare').props.onClick as () => void)()
    expect(ownSendCall).not.toHaveBeenCalled()
  })

  it('shows a refusal of the checks, and still no bytes', async () => {
    vi.mocked(ownSendCall).mockRejectedValue(new Error('The Safe or registration changed. The payment remains pending.'))
    const tree = draw(own)
    ;(one(tree, 'own-send-prepare').props.onClick as () => void)()
    await flush()
    expect(hooks.sets).toContainEqual([1, 'The Safe or registration changed. The payment remains pending.'])
    expect(hooks.sets.some(([i, v]) => i === ACTION_STATES && v)).toBe(false)
  })

  it('then shows the network, the Safe, the data to copy and all of it as text', () => {
    hooks.seed.set(ACTION_STATES, { chain: 84532, to: SAFE, data: DATA, hash: HASH })
    const tree = draw(own)
    expect(one(tree, 'own-send-prepare')).toBeUndefined()
    expect(one(tree, 'own-send-call').props['data-chain']).toBe(84532)
    expect(text(one(tree, 'own-send-call'))).toContain('Send this from an account of yours on Base Sepolia to your Safe, with no ETH attached:')
    expect(one(tree, 'own-send-data').props['data-bytes']).toBe(204)
    expect(text(one(tree, 'own-send-data'))).toContain('Data · 204 bytes')
    expect(text(one(tree, 'own-send-copy-data'))).toContain(OWN_TEXTS.copyData)
    expect(text(one(tree, 'own-send-copy-all'))).toContain(OWN_TEXTS.copyAll)
    expect(text(tree)).toContain(OWN_TEXTS.after(3n))
    // whoever sends it, and however it reaches the Safe, the wallet reads the outcome: no text says
    // that some kind of account can't send it
    expect(text(tree)).not.toMatch(/can’t send|can't send/)
    // no sending page in this build: the copy path alone
    expect(one(tree, 'own-send-page')).toBeUndefined()
  })

  it('hands the exact bytes to the copy buttons', () => {
    hooks.seed.set(ACTION_STATES, { chain: 84532, to: SAFE, data: DATA, hash: HASH })
    hooks.n = 0
    const drawn = OwnSend({ env: ENV as never, pending: own, what: 'payment', open: true, disabled: false })
    expect(part(drawn, 'own-send-copy-data')!.props.text).toBe(DATA)
    expect(JSON.parse(part(drawn, 'own-send-copy-all')!.props.text as string)).toEqual({ chainId: 84532, to: SAFE, value: '0', data: DATA })
  })

  it('links to the sending page where the build names one, in a new tab and without a referrer', () => {
    vi.stubEnv('VITE_SEND_PAGE', 'https://example.org/send/')
    hooks.seed.set(ACTION_STATES, { chain: 84532, to: SAFE, data: DATA, hash: HASH })
    const link = one(draw(own), 'own-send-page')
    expect(link.props).toMatchObject({ href: `https://example.org/send/#c=84532&to=${SAFE}&data=${DATA}`, target: '_blank', rel: 'noopener noreferrer' })
    expect(text(link)).toBe(OWN_TEXTS.open)
  })

  it('never shows another transaction’s bytes for this one', () => {
    hooks.seed.set(ACTION_STATES, { chain: 84532, to: SAFE, data: DATA, hash: `0x${'cd'.repeat(32)}` })
    const tree = draw(own)
    expect(one(tree, 'own-send-call')).toBeUndefined()
    expect(one(tree, 'own-send-prepare')).toBeDefined()
  })

  it('takes the hash of the transaction the own account sent, where the screen gives the way on', async () => {
    const SENT = `0x${'cd'.repeat(32)}` as Hex
    // no field where the screen gives no way on
    expect(one(draw(own), 'own-send-sent')).toBeUndefined()
    const onFound = vi.fn()
    // nothing typed: the button is off, and a press that got through asks nothing
    let tree = draw(own, { onFound })
    expect(text(one(tree, 'own-send-sent'))).toContain(OWN_TEXTS.sentAlready)
    expect(one(tree, 'own-send-use-hash').props.disabled).toBe(true)
    ;(one(tree, 'own-send-use-hash').props.onClick as () => void)()
    await flush()
    expect(noteOwnTransaction).not.toHaveBeenCalled()
    // typed, with a space around it: the wallet reads that transaction for this payment, and the screen's check goes on
    hooks.seed.set(SENT_STATE, ` ${SENT} `)
    vi.mocked(noteOwnTransaction).mockResolvedValue(undefined)
    tree = draw(own, { onFound })
    expect(one(tree, 'own-send-hash').props.value).toBe(` ${SENT} `)
    ;(one(tree, 'own-send-use-hash').props.onClick as () => void)()
    await flush()
    expect(vi.mocked(noteOwnTransaction).mock.calls).toEqual([[ENV, LOCAL, HASH, SENT]])
    expect(onFound).toHaveBeenCalledOnce()
    // not this payment's transaction: said, and the check doesn't run
    vi.mocked(noteOwnTransaction).mockRejectedValue(new Error(NOT_THIS_PAYMENT))
    hooks.sets.length = 0
    tree = draw(own, { onFound })
    ;(one(tree, 'own-send-use-hash').props.onClick as () => void)()
    await flush()
    expect(hooks.sets).toContainEqual([1, NOT_THIS_PAYMENT])
    expect(onFound).toHaveBeenCalledOnce()
    // busy: nothing
    tree = draw(own, { onFound, disabled: true })
    expect([one(tree, 'own-send-hash').props.disabled, one(tree, 'own-send-use-hash').props.disabled]).toEqual([true, true])
  })

  it('the field by itself, once the nonce is used: its own steps and error, and the hash read for this payment', async () => {
    const SENT = `0x${'cd'.repeat(32)}` as Hex
    const onFound = vi.fn()
    const field = (disabled = false) => {
      hooks.n = 0
      return expand(OwnSentHash({ env: ENV as never, hash: HASH, disabled, onFound }))
    }
    // its own action's states come first, then what is typed
    hooks.seed.set(ACTION_STATES, SENT)
    vi.mocked(noteOwnTransaction).mockResolvedValue(undefined)
    let tree = field()
    expect(one(tree, 'own-send-hash').props.value).toBe(SENT)
    ;(one(tree, 'own-send-use-hash').props.onClick as () => void)()
    await flush()
    expect(vi.mocked(noteOwnTransaction).mock.calls).toEqual([[ENV, LOCAL, HASH, SENT]])
    expect(onFound).toHaveBeenCalledOnce()
    // the hash of the payment that this one replaced, or of any other transaction: said here
    vi.mocked(noteOwnTransaction).mockRejectedValue(new Error(NOT_THIS_PAYMENT))
    hooks.sets.length = 0
    tree = field()
    ;(one(tree, 'own-send-use-hash').props.onClick as () => void)()
    await flush()
    expect(hooks.sets).toContainEqual([1, NOT_THIS_PAYMENT])
    expect(onFound).toHaveBeenCalledOnce()
    // while the screen is busy: nothing
    tree = field(true)
    expect([one(tree, 'own-send-hash').props.disabled, one(tree, 'own-send-use-hash').props.disabled]).toEqual([true, true])
  })

  it('offers a cancellation for the own account only where the screen gives the way', () => {
    expect(one(draw(relayed), 'own-send-cancel')).toBeUndefined()
    const onCancel = vi.fn()
    const button = one(draw(relayed, { onCancel }), 'own-send-cancel')
    expect(text(button)).toBe(OWN_TEXTS.cancelInstead)
    ;(button.props.onClick as () => void)()
    expect(onCancel).toHaveBeenCalledOnce()
  })
})

describe('the pending screen in a build with a relayer', () => {
  const wallet = { safe: SAFE, owner: SAFE, nonce: 0n, balance: parseEther('0.0025') } as never
  const pending = (receiver: string, total: bigint, more: object = {}): PendingTransfer => ({
    safe: SAFE, receiver, to: TO, value: parseEther('0.0001'), nonce: 0n, hash: HASH, total,
    intent: { kind: 'eth', to: TO, value: parseEther('0.0001'), nonce: 0n }, original: undefined, included: undefined, ...more,
  } as never)
  const ownSigned = pending(zeroAddress, 0n)
  const relayed = pending(FEE_ACCOUNT, FEE)
  /** The screen as drawn, its parts not called, and how many states it has itself. */
  const draw = (p: PendingTransfer, at = wallet, reopen = vi.fn()) => {
    hooks.n = 0
    hooks.effects.length = 0
    const drawn = WalletSend({ wallet: at, chain: 84532, pending: p, reopen, reload: vi.fn() })
    return { drawn, states: hooks.n, tree: expand(drawn), reopen }
  }
  /** The order of the cancellation under review among the screen's states
   * (wallet-send-pending.test.ts, CANCEL_STATE). */
  const CANCEL_STATE = 8

  beforeEach(() => {
    vi.stubEnv('VITE_FLAT_RELAYER', RELAY)
  })

  it('has no resend for a payment signed for the own account: the fold is open in its place', () => {
    const { drawn, tree } = draw(ownSigned)
    // the head says that it waits for the person, not that it may still execute by itself
    expect(text(one(tree, 'pending-panel'))).toContain('Signed, not sent yet')
    expect(text(one(tree, 'pending-panel'))).not.toContain('Already signed')
    expect(text(one(tree, 'pending-kind'))).toBe('This payment waits for you to send it. It executes once an account of your own has sent it: see “Send it yourself” below.')
    expect(part(drawn, 'retry-payment')).toBeUndefined()
    expect(one(tree, 'pending-resend-note')).toBeUndefined()
    expect(text(one(tree, 'relayer-cost'))).toBe(OWN_FEE)
    expect(text(tree)).not.toContain('Maximum fee')
    const fold = partOf(drawn, OwnSend)!
    expect(fold.props).toMatchObject({ open: true, what: 'payment', disabled: false, pending: ownSigned })
    // a cancellation for the own account is in the fold; Cancel tx is the relayer's, as for any payment
    expect(typeof fold.props.onCancel).toBe('function')
    expect(one(tree, 'own-send').props.open).toBe(true)
    // Check receipt and Cancel tx stay
    expect(one(tree, 'check-receipt')).toBeDefined()
    expect(one(tree, 'review-cancel')).toBeDefined()
  })

  it('keeps the resend for a payment signed for the relayer, and adds the fold, closed', () => {
    const { drawn, tree } = draw(relayed)
    expect(text(one(tree, 'pending-kind'))).toBe('This payment may still execute. Check its receipt before sending again.')
    expect(part(drawn, 'retry-payment')).toBeDefined()
    expect(text(one(tree, 'pending-resend-note'))).toContain('asks the relayer to send')
    expect(text(one(tree, 'relayer-cost'))).toContain('Maximum fee 0.000363 ETH')
    const fold = partOf(drawn, OwnSend)!
    expect(fold.props).toMatchObject({ open: false, what: 'payment' })
    expect(typeof fold.props.onCancel).toBe('function')
  })

  it('points to the fold for a payment signed for another relayer than the build’s: no resend and no relayer’s cancellation', () => {
    const { drawn, tree } = draw(pending(FEE_ACCOUNT, FEE, { elsewhere: true }))
    expect(text(one(tree, 'pending-elsewhere'))).toBe('This payment was signed for a relayer that this version of your wallet doesn’t use, so it can’t be sent again from here. You can send it yourself, or cancel it from your own account: see “Send it yourself” below.')
    expect(part(drawn, 'retry-payment')).toBeUndefined()
    expect(one(tree, 'pending-resend-note')).toBeUndefined()
    expect(one(tree, 'review-cancel')).toBeUndefined()
    expect(one(tree, 'check-receipt')).toBeDefined()
    const fold = partOf(drawn, OwnSend)!
    expect(fold.props).toMatchObject({ open: true, what: 'payment' })
    expect([typeof fold.props.onCancel, typeof fold.props.onFound]).toEqual(['function', 'function'])
    // a cancellation signed for that relayer: the fold sends it, and nothing cancels it
    const cancel = draw(pending(FEE_ACCOUNT, FEE, { elsewhere: true, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 0n },
      original: { hash: `0x${'cd'.repeat(32)}`, to: TO, value: 1n, intent: { kind: 'eth', to: TO, value: 1n, nonce: 0n } } }))
    expect(text(one(cancel.tree, 'pending-elsewhere'))).toBe('This cancellation was signed for a relayer that this version of your wallet doesn’t use, so it can’t be sent again from here. You can send it yourself: see “Send it yourself” below.')
    expect(partOf(cancel.drawn, OwnSend)!.props.onCancel).toBeUndefined()
    // once its nonce is used, nothing of this shows
    const used = { safe: SAFE, owner: SAFE, nonce: 1n, balance: parseEther('0.0025') } as never
    expect(one(draw(pending(FEE_ACCOUNT, FEE, { elsewhere: true }), used).tree, 'pending-elsewhere')).toBeUndefined()
  })

  it('once the nonce is used: no fold, and the field for the hash of the transaction that used it while no block is known', async () => {
    const used = { safe: SAFE, owner: SAFE, nonce: 1n, balance: parseEther('0.0025') } as never
    for (const p of [relayed, ownSigned]) {
      const { drawn, tree } = draw(p, used)
      expect(partOf(drawn, OwnSend)).toBeUndefined()
      const field = partOf(drawn, OwnSentHash)!
      expect(field.props).toMatchObject({ hash: HASH, disabled: false, used: 0n })
      expect(field.props.act).toBeUndefined()
      expect(text(one(tree, 'own-send-sent'))).toContain('Safe nonce 0 is used. If Check receipt doesn’t find the transaction that used it, paste its hash here: the one your account sent, or the one a block explorer shows for your Safe.')
      expect(one(tree, 'check-receipt')).toBeDefined()
      expect(part(drawn, 'retry-payment')).toBeUndefined()
    }
    // a hash that the wallet read for this payment: the screen's check follows
    vi.mocked(resolveFlatPayment).mockRejectedValue(new Error('not final'))
    ;(partOf(draw(relayed, used).drawn, OwnSentHash)!.props.onFound as () => void)()
    await flush()
    expect(resolveFlatPayment).toHaveBeenCalledOnce()
    const SENT = `0x${'cd'.repeat(32)}` as Hex
    // a block is known for it: the wallet checks that one, and asks for no hash
    const seen = pending(FEE_ACCOUNT, FEE, { included: { transaction: SENT, block: 7n, status: 'paid' } })
    expect(partOf(draw(seen, used).drawn, OwnSentHash)).toBeUndefined()
    // the nonce still open: the field is the fold's
    expect(partOf(draw(relayed).drawn, OwnSentHash)).toBeUndefined()
  })

  it('offers neither in a build without a relayer', () => {
    const used = { safe: SAFE, owner: SAFE, nonce: 1n, balance: parseEther('0.0025') } as never
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(partOf(draw(relayed, used).drawn, OwnSentHash)).toBeUndefined()
    const local = draw(ownSigned)
    expect(partOf(local.drawn, OwnSend)).toBeUndefined()
    // a local chain without a relayer resends directly, as before
    expect(part(local.drawn, 'retry-payment')).toBeDefined()
    expect(text(one(local.tree, 'relayer-cost'))).toContain('Maximum fee')
  })

  it('reviews the cancellation of a payment signed for the own account with the relayer’s quote: the way back to a relayer', async () => {
    vi.mocked(readFlat).mockResolvedValue(wallet)
    vi.mocked(quoteFlat).mockResolvedValue({ total: FEE, receiver: FEE_ACCOUNT } as never)
    const { tree } = draw(ownSigned)
    ;(one(tree, 'review-cancel').props.onClick as () => void)()
    await flush()
    expect(quoteFlat).toHaveBeenCalledOnce()
    const set = hooks.sets.find(([i, v]) => i === CANCEL_STATE && v)
    expect(set?.[1]).toMatchObject({ wallet, quote: { total: FEE, receiver: FEE_ACCOUNT } })
    expect(set?.[1]).not.toHaveProperty('own')
  })

  it('reviews it for the own account from the fold, without asking the relayer', async () => {
    vi.mocked(readFlat).mockResolvedValue(wallet)
    const { drawn } = draw(ownSigned)
    ;(partOf(drawn, OwnSend)!.props.onCancel as () => void)()
    await flush()
    expect(quoteFlat).not.toHaveBeenCalled()
    expect(hooks.sets.find(([i, v]) => i === CANCEL_STATE && v)?.[1]).toMatchObject({ wallet, quote: undefined, own: true })
  })

  it('signs the relayer’s cancellation of a payment signed for the own account through the relayer', async () => {
    hooks.seed.set(CANCEL_STATE, { wallet, quote: { total: FEE, receiver: FEE_ACCOUNT } })
    vi.mocked(cancelPendingFlat).mockResolvedValue({ status: 'success' } as never)
    const { drawn, tree } = draw(ownSigned)
    expect(text(one(tree, 'cancel-fee'))).toContain('Maximum fee 0.000363 ETH')
    ;(part(drawn, 'hold-cancel')!.props.onDone as () => void)()
    await flush()
    expect(cancelPendingFlat).toHaveBeenCalledOnce()
    expect(vi.mocked(cancelPendingFlat).mock.calls[0].slice(0, 3)).toEqual([ENV, LOCAL, HASH])
    expect(signOwnCancel).not.toHaveBeenCalled()
  })

  it('reviews the cancellation of a relayed payment with the relayer’s quote, and for the own account from the fold', async () => {
    vi.mocked(readFlat).mockResolvedValue(wallet)
    vi.mocked(quoteFlat).mockResolvedValue({ total: FEE, receiver: FEE_ACCOUNT } as never)
    const first = draw(relayed)
    ;(one(first.tree, 'review-cancel').props.onClick as () => void)()
    await flush()
    expect(quoteFlat).toHaveBeenCalledOnce()
    expect(hooks.sets.find(([i, v]) => i === CANCEL_STATE && v)?.[1]).not.toHaveProperty('own')
    hooks.sets.length = 0
    vi.mocked(quoteFlat).mockClear()
    const second = draw(relayed)
    ;(partOf(second.drawn, OwnSend)!.props.onCancel as () => void)()
    await flush()
    expect(quoteFlat).not.toHaveBeenCalled()
    expect(hooks.sets.find(([i, v]) => i === CANCEL_STATE && v)?.[1]).toMatchObject({ own: true, quote: undefined })
  })

  it('says of such a cancellation that the own account sends it, and signs it without a relayer', async () => {
    hooks.seed.set(CANCEL_STATE, { wallet, own: true })
    vi.mocked(signOwnCancel).mockResolvedValue(`0x${'ef'.repeat(32)}`)
    const { drawn, tree, reopen } = draw(ownSigned)
    expect(text(one(tree, 'cancel-fee'))).toBe(OWN_TEXTS.cancelOwn)
    // while it is reviewed, the fold makes way for its hold
    expect(partOf(drawn, OwnSend)).toBeUndefined()
    ;(part(drawn, 'hold-cancel')!.props.onDone as () => void)()
    await flush()
    expect(signOwnCancel).toHaveBeenCalledOnce()
    expect(vi.mocked(signOwnCancel).mock.calls[0].slice(0, 3)).toEqual([ENV, LOCAL, HASH])
    expect(cancelPendingFlat).not.toHaveBeenCalled()
    expect(reopen).toHaveBeenCalledOnce()
    // the review closes
    expect(hooks.sets).toContainEqual([CANCEL_STATE, undefined])
  })

  it('never resends or cancels by itself: drawn and with its effects run, it sends and signs nothing', async () => {
    for (const p of [ownSigned, relayed]) {
      draw(p)
      // the screen's own effects, started as preact would start them
      const ends = hooks.effects.splice(0).map((f) => f()).filter((c): c is () => void => typeof c === 'function')
      await flush()
      ends.forEach((end) => end())
    }
    expect(quoteFlat).not.toHaveBeenCalled()
    expect(resumeFlatPayment).not.toHaveBeenCalled()
    expect(signOwnCancel).not.toHaveBeenCalled()
    expect(cancelPendingFlat).not.toHaveBeenCalled()
    expect(ownSendCall).not.toHaveBeenCalled()
  })
})

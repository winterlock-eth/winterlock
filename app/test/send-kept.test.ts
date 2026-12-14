// Send off on a token's page as on Home (#192; lib/send-state.ts): Home keeps its decision as soon as
// its read of the Safe comes back, also where it has moved on meanwhile (a token row tapped before
// the read came back); a token's page shows the decision kept at once, then reads the Safe once and
// takes its own. Nothing here renders preact: the hooks are a first render's, the effects run where
// a test runs them, with no network, and the Safe's read is what the test answers.

import { getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import type { AdminSafeView } from '../src/lib/admin-flows'
import type { AdminDeviceRecord } from '../src/lib/db'
import { PRICED } from '../src/lib/prices'
import { keptSend, noteSend } from '../src/lib/send-state'
import { SafeScreen } from '../src/screens/safe-home'
import { TokenScreen } from '../src/screens/token'
import { freshDb } from './helpers'

/** A first render's hooks: each state's first value and what it is set to after; the effects, unrun. */
const hooks = vi.hoisted(() => ({ effects: [] as (() => unknown)[], sets: [] as { from: unknown; to: unknown }[], app: null as unknown }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const from = typeof v === 'function' ? (v as () => unknown)() : v
    return [from, (to: unknown) => hooks.sets.push({ from, to })]
  },
  useEffect: (f: () => unknown) => {
    hooks.effects.push(f)
  },
  useLayoutEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => hooks.app,
  useId: () => 'id',
  useMemo: (f: () => unknown) => f(),
  useCallback: (f: unknown) => f,
}))

/** The Safe's read (lib/admin-flows.ts, adminSafeView), as the test answers it, and how often it was asked. */
const safeRead = vi.hoisted(() => ({ answer: (): Promise<unknown> => new Promise(() => {}), count: 0 }))
vi.mock('../src/lib/admin-flows', async (orig) => ({
  ...(await orig<typeof import('../src/lib/admin-flows')>()),
  adminSafeView: () => {
    safeRead.count++
    return safeRead.answer()
  },
}))

afterEach(() => vi.unstubAllGlobals())

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OTHER = getAddress('0x5afe00000000000000000000000000000000beef')
const DEV = { owner: '0x00000000000000000000000000000000000000a1', publicKey: '0x01' } as unknown as AdminDeviceRecord
const USDC_1 = PRICED[1][2].token!
const view = (left: number) =>
  ({ state: { nonce: 8, threshold: 1, owners: [], version: '1.4.1' }, isOwner: true, problem: null, tree: { start: 0, height: 4 }, left, capacity: 8, balance: 0n }) as unknown as AdminSafeView
const EXHAUSTED = view(0)
const CAN_SIGN = view(5)

/** A browser with no network, this signer's. */
async function browser() {
  vi.stubGlobal('fetch', () => Promise.reject(new TypeError('offline')))
  const { db } = await freshDb()
  hooks.app = { env: { db }, adminDevice: DEV }
}

/** `c` called once, its effects run, each stopped after where `leave`; what its states were set to. */
async function run<P>(c: (p: P) => unknown, props: P, o: { leave?: boolean } = {}) {
  hooks.effects.length = 0
  hooks.sets.length = 0
  const tree = c(props)
  const stops = hooks.effects.map((f) => f()).filter((s): s is () => void => typeof s === 'function')
  if (o.leave) for (const s of stops) s()
  return tree as { props: Record<string, unknown> }
}
const settle = async () => {
  for (let i = 0; i < 10; i++) await new Promise((r) => setTimeout(r, 0))
}

describe('Home keeps its decision as soon as its read comes back (#192)', () => {
  it('also where it has moved on before the read came back: a token’s page opened meanwhile takes it', async () => {
    await browser()
    noteSend(DEV, 11155111, SAFE, CAN_SIGN)
    let answer!: (v: AdminSafeView) => void
    safeRead.answer = () => new Promise((r) => (answer = r))
    safeRead.count = 0
    // Home reads the Safe; the member taps a token row before the read comes back
    await run(SafeScreen, { chain: 11155111, safe: SAFE }, { leave: true })
    expect(safeRead.count).toBe(1)
    answer(EXHAUSTED)
    await settle()
    expect(keptSend(DEV, 11155111, SAFE)).toBe('Payment keys exhausted')
    // Home gone, its own state isn't set
    expect(hooks.sets.filter((s) => s.to === EXHAUSTED)).toEqual([])
  })
})

describe('a token’s page: Home’s decision at once, then the Safe read once (#192)', () => {
  it('shows the decision kept, reads the Safe once all the same, and takes the newer one', async () => {
    await browser()
    noteSend(DEV, 1, SAFE, EXHAUSTED)
    safeRead.answer = async () => CAN_SIGN
    safeRead.count = 0
    const page = await run(TokenScreen, { chain: 1, safe: SAFE, token: USDC_1 })
    expect(page.props.noSend).toBe('Payment keys exhausted')
    await settle()
    expect(safeRead.count).toBe(1)
    expect(hooks.sets).toContainEqual({ from: 'Payment keys exhausted', to: null })
    expect(keptSend(DEV, 1, SAFE)).toBeNull()
  })

  it('a read that fails keeps the decision kept; with none kept, it says why', async () => {
    await browser()
    noteSend(DEV, 1, SAFE, EXHAUSTED)
    safeRead.answer = async () => {
      throw new Error('the endpoint is down')
    }
    await run(TokenScreen, { chain: 1, safe: SAFE, token: USDC_1 })
    await settle()
    expect(hooks.sets.filter((s) => s.from === 'Payment keys exhausted')).toEqual([])
    expect(keptSend(DEV, 1, SAFE)).toBe('Payment keys exhausted')
    // another Safe, nothing kept for it: off while it reads, then why
    const page = await run(TokenScreen, { chain: 1, safe: OTHER, token: USDC_1 })
    expect(page.props.noSend).toBeUndefined()
    await settle()
    expect(hooks.sets).toContainEqual({ from: undefined, to: 'the endpoint is down' })
  })
})

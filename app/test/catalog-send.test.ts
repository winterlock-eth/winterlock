// The play page's Send (play/catalog-send.tsx): the list's rows on one network from what Home reads
// there, and the catalog's stand-in signature. The hold hands the review to the port's sign (Send's
// own tests, send-screen.test.ts); here, the catalog gives Send a port that signs, nothing is signed
// or sent, and once its moment has passed the catalog shows the stand-in run of what follows a
// signature (StandInResult; screens/send-result.tsx), the review in hand and the way back to Home. CatalogSend is called as a function, its one state kept by a small stand-in for preact's
// hooks; the app's context and the member's own accounts are given here.

import type { VNode } from 'preact'
import { type Address, getAddress, parseEther, zeroAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'

const H = vi.hoisted(() => ({ slots: [] as unknown[], index: 0, own: null as unknown, app: null as unknown }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const i = H.index++
    if (!(i in H.slots)) H.slots[i] = typeof v === 'function' ? (v as () => unknown)() : v
    return [H.slots[i], (x: unknown) => void (H.slots[i] = x)]
  },
}))
vi.mock('../src/app', async (orig) => ({ ...(await orig<typeof import('../src/app')>()), useApp: () => H.app }))
vi.mock('../src/screens/switcher', async (orig) => ({ ...(await orig<typeof import('../src/screens/switcher')>()), useJoinedOwn: () => H.own }))

import { detailPage } from '../src/lib/activity'
import type { SendPort, SendReview } from '../src/lib/send-port'
import { CatalogSend, StandInResult, listRows, standInHash } from '../src/play/catalog-send'
import { Send } from '../src/screens/send'

const CHAIN = 11155111
const ARB = 42161
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const BOB = getAddress('0xb0b0000000000000000000000000000000000002')
const USDC = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const WETH = getAddress('0xfff9976782d46cc05630d1f6ebab18b2324d6b14')

type El = VNode<Record<string, unknown>>
const isEl = (n: unknown): n is El => !!n && typeof n === 'object' && 'type' in n && 'props' in n
const kids = (n: unknown): unknown[] => (isEl(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: El) => boolean): El[] => [...(isEl(n) && f(n) ? [n] : []), ...kids(n).flatMap((x) => find(x, f))]
const words = (n: unknown): string => (typeof n === 'string' ? n : kids(n).map(words).join(''))

afterEach(() => {
  vi.useRealTimers()
  H.slots = []
})

describe('the catalog’s Send list rows', () => {
  const held = { eth: parseEther('0.42'), usdc: 320_000000n, main: [{ token: WETH, symbol: 'WETH', decimals: 18, balance: parseEther('0.05') }], choice: { hidden: [], shown: [] } }

  it('the list’s network: its ETH, the relayer’s USDC, then the tokens Home lists', () => {
    expect(listRows(CHAIN, CHAIN, held, USDC).map((r) => [r.chain, r.token, r.symbol, r.balance])).toEqual([
      [CHAIN, null, 'ETH', parseEther('0.42')],
      [CHAIN, USDC, 'USDC', 320_000000n],
      [CHAIN, WETH, 'WETH', parseEther('0.05')],
    ])
  })

  it('another network: its ETH only where some is held; the USDC not where it is hidden', () => {
    expect(listRows(ARB, CHAIN, { ...held, eth: 0n, choice: { hidden: [USDC], shown: [] } }, USDC).map((r) => r.symbol)).toEqual(['WETH'])
    expect(listRows(ARB, CHAIN, { ...held, usdc: 0n }, USDC).map((r) => [r.chain, r.symbol])).toEqual([
      [ARB, 'ETH'],
      [ARB, 'WETH'],
    ])
  })
})

describe('the catalog’s stand-in signature', () => {
  const draw = (rest: string[] = ['pick', 'native']) => {
    H.index = 0
    return CatalogSend({ chain: CHAIN, safe: SAFE, rest }) as El | null
  }
  const review: SendReview = { to: BOB, amount: parseEther('0.01'), decimals: 18, unit: 'ETH', nonce: 2, fee: { total: 220_000_000_000_000n, coin: 'ETH', receiver: zeroAddress }, less: false, check: null, listed: [] }

  it('draws nothing while the member’s own accounts are read', () => {
    H.own = null
    H.app = { env: { db: null, core: null }, safeAccount: null }
    expect(draw()).toBeNull()
  })

  it('gives Send a port that signs, so the hold is on; straight after the hold, the stand-in run over the review, its way back to Home', async () => {
    H.own = { wallet: SAFE, accounts: [] }
    H.app = { env: { db: null, core: null }, safeAccount: null }
    const form = draw()!
    expect(form.type).toBe(Send)
    const port = form.props.port as SendPort
    expect([port.chain, port.safe, port.homeChain, port.paths.home]).toEqual([CHAIN, SAFE, CHAIN, `/safe/${CHAIN}/${SAFE}`])
    expect(port.sign).toBeTypeOf('function')
    const steps: string[] = []
    void port.sign!(review, (s) => steps.push(s))
    // no step under the review: the payment's screen is there at once, over the review it keeps
    expect(steps).toEqual([])
    const held = draw()!
    expect(held.type).toBe(Send)
    const done = held.props.over as El
    expect([done.type, done.props.home, done.props.review, done.props.chain, done.props.details]).toEqual([StandInResult, `/safe/${CHAIN}/${SAFE}`, review, CHAIN, detailPage(CHAIN, SAFE, CHAIN, standInHash(review, 'safe'))])
  })

  it('a stand-in payment that came back unsaved: the review again, with why', () => {
    H.own = { wallet: SAFE, accounts: [] }
    H.app = { env: { db: null, core: null }, safeAccount: null }
    void (draw()!.props.port as SendPort).sign!(review, () => {})
    ;((draw()!.props.over as El).props.onUnsent as (why: string) => void)('RPC down')
    const back = draw()!
    expect([back.type, back.props.over, back.props.unsent]).toEqual([Send, null, { why: 'RPC down' }])
  })

  it('a form on another network leads back to the list on the Home’s network; one from a token’s page, to that page', () => {
    H.own = { wallet: SAFE, accounts: [] }
    H.app = { env: { db: null, core: null }, safeAccount: null }
    const same = draw(['pick', 'native', 'home', String(CHAIN)])
    // the route's network is the Home's here: nothing named after it
    expect((same!.props.port as SendPort).paths.list).toBe(`/safe/${CHAIN}/${SAFE}/send`)
    H.slots = []
    H.index = 0
    const other = CatalogSend({ chain: ARB, safe: SAFE, rest: ['pick', 'native', 'home', String(CHAIN)] }) as El
    const port = other.props.port as SendPort
    expect([port.chain, port.homeChain, port.paths.home, port.paths.list, other.props.back]).toEqual([ARB, CHAIN, `/safe/${CHAIN}/${SAFE}`, `/safe/${CHAIN}/${SAFE}/send`, undefined])
    expect(port.paths.pick(ARB, USDC as Address)).toBe(`/safe/${ARB}/${SAFE}/send/pick/${USDC}/home/${CHAIN}`)
    H.slots = []
    H.index = 0
    const fromToken = CatalogSend({ chain: ARB, safe: SAFE, rest: ['token', 'native', 'home', String(CHAIN)] }) as El
    expect([fromToken.props.token, fromToken.props.back]).toEqual([null, `/safe/${CHAIN}/${SAFE}/token/native/${ARB}`])
  })
})

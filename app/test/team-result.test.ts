// A shared Safe's send beside the wallet's (Q300): the hold's words on both reviews (screens/send.tsx,
// holdLabel); which queued transactions a co-signer reviews as Send's review shows a payment
// (screens/transaction.tsx, sendable); and the result screen after a hold on a team Safe's
// transaction (screens/team-send.tsx, TeamResult), rendered into a small DOM (test/mini-dom.ts) with
// the result screen itself a stand-in that keeps the props it is given, as the wallet's own
// payment's is (flat-result.test.ts): Waiting for signatures or Sending as the hold's run runs, its
// steps unsaid; Check receipt in its block alone; a refusal before anything was signed ends Failed in
// its words; a post that failed is held to send again; one already on its way is followed at once;
// Transaction details once Paid (its route opening it: flat-result.test.ts).

import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { encodeFunctionData, getAddress, parseAbi } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import type { TeamStanding } from '../src/lib/team-send'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({ shown: [] as Record<string, unknown>[] }))
vi.mock('../src/lib/recipient-book', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipient-book')>()), addressBook: async () => [] }))
vi.mock('../src/screens/send-result', async (orig) => ({
  ...(await orig<typeof import('../src/screens/send-result')>()),
  SendResult: (p: Record<string, unknown>) => {
    F.shown.push(p)
    return null
  },
}))

const { TeamResult } = await import('../src/screens/team-send')
const { holdLabel } = await import('../src/screens/send')
const { sendable } = await import('../src/screens/transaction')
const { decode, safeTx } = await import('../src/lib/safe')
const { Refused } = await import('../src/lib/keylog')

const CHAIN = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const USDC = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const RELAYER = getAddress('0x00000000000000000000000000000000000fee00')
const HASH = `0x${'ab'.repeat(32)}` as const
const TX = `0x${'cd'.repeat(32)}` as const
const env = { db: {} as IDBDatabase, core: {} as never }
const own = { accounts: [], wallets: [] } as never

describe('the hold’s words', () => {
  it('“Hold to sign and send” where the hold sends it; “Hold to sign” where others still sign; “anyway” where a warning stands', () => {
    expect([holdLabel(undefined, false), holdLabel(true, false), holdLabel(false, false)]).toEqual(['Hold to sign and send', 'Hold to sign and send', 'Hold to sign'])
    expect([holdLabel(true, true), holdLabel(false, true)]).toEqual(['Hold to sign and send anyway', 'Hold to sign anyway'])
  })
})

describe('a queued transaction reviewed as Send’s review shows a payment', () => {
  const look = (t: ReturnType<typeof safeTx>, tokens = {}) => {
    const d = decode(t, SAFE)
    return sendable(t, d.decoded, d.warnings, tokens)
  }
  const refund = { baseGas: 220_000n, gasPrice: 10n ** 9n, refundReceiver: RELAYER }
  const transfer = encodeFunctionData({ abi: parseAbi(['function transfer(address to, uint256 amount) returns (bool)']), functionName: 'transfer', args: [TO, 5_000000n] })

  it('ETH, the relayer’s refund in ETH, or none', () => {
    expect(look(safeTx({ to: TO, value: 10n ** 16n, nonce: 5n, ...refund }))).toEqual({ to: TO, amount: 10n ** 16n, decimals: 18, unit: 'ETH' })
    expect(look(safeTx({ to: TO, value: 1n, nonce: 5n }))).toMatchObject({ to: TO, amount: 1n })
  })

  it('a token whose figures were read; one not read keeps the review’s own look', () => {
    const t = safeTx({ to: USDC, data: transfer, nonce: 5n, ...refund })
    expect(look(t, { [USDC.toLowerCase()]: { symbol: 'USDC', decimals: 6 } })).toEqual({ to: TO, token: USDC, amount: 5_000000n, decimals: 6, unit: 'USDC' })
    expect(look(t)).toBeNull()
  })

  it('a delegatecall, a refund in a token or to whoever executes it, keep the review’s own look', () => {
    expect(look(safeTx({ to: TO, value: 1n, nonce: 5n, operation: 1 }))).toBeNull()
    expect(look(safeTx({ to: TO, value: 1n, nonce: 5n, ...refund, gasToken: USDC }))).toBeNull()
    expect(look(safeTx({ to: TO, value: 1n, nonce: 5n, ...refund, refundReceiver: getAddress('0x0000000000000000000000000000000000000000') }))).toBeNull()
  })
})

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  F.shown.length = 0
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const last = () => F.shown[F.shown.length - 1]
/** The progress and error lines under the result (Progress, ErrorLine). */
const lines = () => last().children as { props: { step?: unknown; error?: string | null } }[]

/** The result after a hold whose run is `start` (none: already on its way), where it stands read by
 * `standing`; `sends`: the hold sends it. */
async function result(o: { start?: (step: (s: string) => void) => Promise<unknown>; standing: () => Promise<TeamStanding>; sends?: boolean; details?: string; onAgain?: () => void; onRefused?: () => void }) {
  const handIn = vi.fn(async () => {})
  const review = { to: TO, amount: 10n ** 16n, decimals: 18, unit: 'ETH', sends: o.sends }
  // a screen of its own each time, as after each hold
  await act(() => render(null, root as never))
  await act(() => render(h(TeamResult, { env: env as never, chain: CHAIN, home: `/safe/${CHAIN}/${SAFE}`, own, review, hash: HASH, details: o.details, start: o.start, standing: o.standing, handIn, onAgain: o.onAgain, onRefused: o.onRefused }), root as never))
  for (let i = 0; i < 5; i++) await settle()
  return handIn
}

describe('the result after a hold on a team Safe’s transaction', () => {
  it('a hold that only signs: Waiting for signatures while it runs, its steps unsaid as the wallet’s are; then the count', async () => {
    let done = () => {}
    const start = vi.fn((step: (s: string) => void) => {
      step('Signing the payment')
      return new Promise<void>((r) => (done = r))
    })
    const standing = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }))
    await result({ start, standing, sends: false })
    expect(last()).toMatchObject({ phase: 'signatures', hash: null, safeTxHash: HASH, onCheck: undefined, onResend: undefined })
    expect(lines()[0].props.step).toBeNull()
    await act(async () => done())
    for (let i = 0; i < 3; i++) await settle()
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 } })
  })

  it('a hold that sends it: Sending, as the wallet’s; Check receipt in its block alone', async () => {
    const at: TeamStanding[] = [{ phase: 'sending' }]
    await result({ start: async () => {}, standing: async () => at[0], sends: true })
    expect(last()).toMatchObject({ phase: 'sending', onCheck: undefined })
    at[0] = { phase: 'included', block: 7n, transaction: TX }
    await result({ start: async () => {}, standing: async () => at[0], sends: true })
    expect(last()).toMatchObject({ phase: 'included', hash: TX, block: 7n })
    expect(last().onCheck).toBeTypeOf('function')
  })

  it('refused before anything was signed: Failed in the refusal’s words; Try again back to the review after that refusal, to a new payment after any failure', async () => {
    const onRefused = vi.fn()
    const standing = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }))
    await result({ start: async () => Promise.reject(new Refused('Winterlock doesn’t sign this. It pays a refund to someone other than the relayer.')), standing, onRefused })
    expect(last()).toMatchObject({ phase: 'failed', hash: null, why: 'Winterlock doesn’t sign this. It pays a refund to someone other than the relayer.', onAgain: onRefused })
    expect(standing).not.toHaveBeenCalled()
    await result({ start: async () => {}, standing: async () => ({ phase: 'failed', transaction: TX, why: 'The payment failed and used the nonce. Check the fee before paying again.' }), onRefused })
    expect(last()).toMatchObject({ phase: 'failed', hash: TX, onAgain: undefined })
    const onAgain = vi.fn()
    await result({ start: async () => {}, standing: async () => ({ phase: 'failed', transaction: TX, why: 'The payment failed and used the nonce. Check the fee before paying again.' }), onAgain })
    expect(last().onAgain).toBe(onAgain)
  })

  it('a post that failed: its error, and the hold that sends the same vote again; fully signed and not handed in: the hold that hands it in', async () => {
    let fail = true
    const start = vi.fn(async () => {
      if (fail) throw new Error('The relayer’s queue didn’t answer.')
    })
    await result({ start, standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), sends: false })
    expect(lines()[1].props.error).toBe('The relayer’s queue didn’t answer.')
    expect(last().onResend).toBeTypeOf('function')
    fail = false
    await act(async () => (last().onResend as () => void)())
    for (let i = 0; i < 3; i++) await settle()
    expect(start).toHaveBeenCalledTimes(2)
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 }, onResend: undefined })
    const handIn = await result({ start: async () => {}, standing: async () => ({ phase: 'ready', have: 2, of: 2 }), sends: true })
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 2, of: 2 } })
    await act(async () => (last().onResend as () => void)())
    expect(handIn).toHaveBeenCalledTimes(1)
  })

  it('already on its way: followed at once, nothing run', async () => {
    const standing = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'paid', transaction: TX }))
    await result({ standing })
    expect(standing).toHaveBeenCalled()
    expect(last()).toMatchObject({ phase: 'paid', hash: TX })
  })
})

describe('Transaction details', () => {
  it('once Paid, as the wallet records it and its Activity lists it; none while it waits for signatures, is sent or in its block, nor after a failure', async () => {
    const DETAILS = `/safe/${CHAIN}/${SAFE}/activity/tx/${HASH}`
    const why = 'The payment failed and used the nonce. Check the fee before paying again.'
    const at: TeamStanding[] = [{ phase: 'signatures', have: 1, of: 2 }, { phase: 'sending' }, { phase: 'included', block: 7n, transaction: TX }, { phase: 'failed', transaction: TX, why }, { phase: 'paid', transaction: TX }]
    for (const s of at) {
      await result({ standing: async () => s, details: DETAILS })
      expect(last()).toMatchObject({ phase: s.phase, details: s.phase === 'paid' ? DETAILS : undefined })
    }
  })
})

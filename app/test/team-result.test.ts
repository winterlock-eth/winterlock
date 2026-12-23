// A shared Safe's send beside the wallet's (Q300): the hold's words on both reviews (screens/send.tsx,
// holdLabel); which queued transactions a co-signer reviews as Send's review shows a payment
// (screens/transaction.tsx, sendable); and the result screen after a hold on a team Safe's
// transaction (screens/team-send.tsx, TeamResult), rendered into a small DOM (test/mini-dom.ts) with
// the result screen itself a stand-in that keeps the props it is given, as the wallet's own
// payment's is (flat-result.test.ts): Waiting for signatures or Sending as the hold's run runs, its
// steps unsaid; Check receipt in its block alone; a failure before this browser's signature was saved leads back to the
// review with why, a refusal after it ends Failed in its words; a post that failed is held to send again; one already on its way is followed at once;
// Transaction details once Paid (its route opening it: flat-result.test.ts).

import { flatTestnets } from '../src/lib/flat-networks'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { encodeFunctionData, getAddress, parseAbi } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import type { TeamProposal, TeamStanding } from '../src/lib/team-send'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({ shown: [] as Record<string, unknown>[] }))
vi.mock('../src/lib/recipient-book', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipient-book')>()), addressBook: async () => [] }))
vi.mock('../src/screens/send-result', async (orig) => ({
  ...(await orig<typeof import('../src/screens/send-result')>()),
  SendResult: (p: Record<string, unknown>) => {
    F.shown.push(p)
    return null
  },
}))

const { ActivityScreen } = await import('../src/screens/activity')
const { ActivityDetail } = await import('../src/screens/activity-detail')
const { TeamResult, TeamSend, teamActions } = await import('../src/screens/team-send')
const { FlatSend } = await import('../src/screens/flat-send')
const { useJoinedOwn, useJoinedOwnState, useJoinedSafes } = await import('../src/screens/switcher')
const { holdLabel } = await import('../src/screens/send')
const { TxScreen, sendable } = await import('../src/screens/transaction')
const { AppContext } = await import('../src/app')
const { WalletContext } = await import('../src/wallet-context')
const { forgetNames } = await import('../src/lib/ens')
const { batchTx, cancelTx, decode, safeTx, toService } = await import('../src/lib/safe')
const { addSafe } = await import('../src/lib/safe-list')
const { Refused } = await import('../src/lib/keylog')
const { POST_TEXTS, postConfirmation, postProposal } = await import('../src/lib/queues')
const { ServiceError } = await import('../src/lib/service')
const { FeeMovedError, RelayerStandingError, TEAM_TEXTS, relayerHoldsVote, teamStanding } = await import('../src/lib/team-send')
const { openDb, writeStrict } = await import('../src/lib/db')
const { FLAT_TEAM_VOTE_PREFIX, setKey } = await import('../src/lib/sealed')
const { IDBFactory } = await import('fake-indexeddb')
const { CHAIN: PLAY_CHAIN, DAVE, OWNER: PLAY_OWNER, PROPOSER, SAFE: PLAY_SAFE, network, settings, standIns } = await import('../src/play/world')
const { safeTxHashOf } = await import('./chain-stand-in')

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
async function result(o: { start?: (step: (s: string) => void) => Promise<unknown>; standing: () => Promise<TeamStanding>; sends?: boolean; details?: string; recheck?: number; onAgain?: () => void; onRefused?: () => void; held?: () => Promise<boolean>; kept?: () => Promise<boolean>; onUnsent?: () => void; renew?: () => Promise<void> }) {
  const handIn = vi.fn(async () => {})
  const review = { to: TO, amount: 10n ** 16n, decimals: 18, unit: 'ETH', sends: o.sends }
  // a screen of its own each time, as after each hold
  await act(() => render(null, root as never))
  await act(() => render(h(TeamResult, { env: env as never, chain: CHAIN, home: `/safe/${CHAIN}/${SAFE}`, own, review, hash: HASH, details: o.details, start: o.start, standing: o.standing, handIn, held: o.held, kept: o.kept, onUnsent: o.onUnsent, recheck: o.recheck, onAgain: o.onAgain, onRefused: o.onRefused, renew: o.renew }), root as never))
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
    expect(last().unsent).toBeFalsy()
  })

  it('a hold that sends it: Sending, as the wallet’s; Check receipt in its block alone', async () => {
    const at: TeamStanding[] = [{ phase: 'sending' }]
    await result({ start: async () => {}, standing: async () => at[0], sends: true })
    expect(last()).toMatchObject({ phase: 'sending', relayed: true, onCheck: undefined })
    // the relayer has put it on its way: Sent, not Paid
    at[0] = { phase: 'sending', sent: true }
    await result({ start: async () => {}, standing: async () => at[0], sends: true, details: '/d' })
    expect(last()).toMatchObject({ phase: 'sent', hash: null, settling: undefined, details: undefined, onCheck: undefined })
    at[0] = { phase: 'included', block: 7n, transaction: TX, ok: false }
    await result({ start: async () => {}, standing: async () => at[0], sends: true })
    expect(last()).toMatchObject({ phase: 'included', hash: TX, block: 7n })
    expect(last().onCheck).toBeTypeOf('function')
  })

  it('failing before this browser’s signature is saved: Failed with why, no hold to send again, and Try again leads to its review; Signing until then', async () => {
    let fail = (_: Error) => {}
    const start = vi.fn(() => new Promise<void>((_, no) => (fail = no)))
    const onUnsent = vi.fn()
    const standing = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }))
    await result({ start, standing, sends: false, kept: async () => false, onUnsent })
    expect(last()).toMatchObject({ phase: 'signatures', signing: true })
    await act(async () => fail(new Error('Your RPC endpoint didn’t answer. You can set another one in Settings, then Networks.')))
    for (let i = 0; i < 3; i++) await settle()
    // the endpoint's trouble in a few words, with the way to set another
    expect(last()).toMatchObject({ phase: 'failed', hash: null, why: 'RPC endpoint didn’t answer.', changeRpc: !flatTestnets(), onResend: undefined })
    expect(onUnsent).not.toHaveBeenCalled()
    ;(last().onAgain as () => void)()
    expect(onUnsent).toHaveBeenCalledTimes(1)
    expect([start.mock.calls.length, standing.mock.calls.length]).toEqual([1, 0])
  })

  it('failing after it is saved, or where that can’t be read: it stays here, the same signature held to send again', async () => {
    const lost = async () => Promise.reject(new ServiceError(POST_TEXTS.lost))
    for (const kept of [async () => true, async () => Promise.reject(new Error('The vault is locked.'))]) {
      const onUnsent = vi.fn()
      await result({ start: lost, standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), sends: false, kept, onUnsent })
      expect(onUnsent).not.toHaveBeenCalled()
      expect(last()).toMatchObject({ phase: 'signatures', signing: false })
      expect(last().onResend).toBeTypeOf('function')
    }
    // the relayer's queue refused it after it was signed: Failed, not "nothing was signed"
    const onUnsent = vi.fn()
    await result({ start: async () => Promise.reject(new Refused('full')), standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), kept: async () => true, onUnsent })
    expect([last().phase, onUnsent.mock.calls.length]).toEqual(['failed', 0])
  })

  it('refused with no signature of this browser to look for: Failed in the refusal’s words; Try again back to the review after that refusal, to a new payment after any failure', async () => {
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

  it('a post that failed: real postProposal and postConfirmation lost answers stay waiting with an error and resend the same signature, never Failed with a new form; fully signed and not handed in: the hold that hands it in', async () => {
    const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
    const SIG = '0x01ab' as const
    const tx = safeTx({ to: TO, value: 10n ** 16n, nonce: 5n })
    let lost = true
    const sentSigs: string[] = []
    const q = {
      chainId: CHAIN,
      relayerUrl: 'https://relayer.example',
      relayer: {
        read: {
          transaction: async () => {
            if (lost) throw new ServiceError('The relayer’s queue didn’t answer (fetch failed)')
            return { safe: SAFE, nonce: 5, safeTxHash: HASH, isExecuted: false, confirmations: [{ owner: OWNER, signature: SIG }] }
          },
        } as never,
        write: {
          propose: async (_s: unknown, _t: unknown, _h: unknown, _o: unknown, sig: string) => {
            sentSigs.push(sig)
            if (lost) throw new ServiceError('The relayer’s queue didn’t answer (fetch failed)')
          },
          confirm: async (_h: unknown, sig: string) => {
            sentSigs.push(sig)
            if (lost) throw new ServiceError('The relayer’s queue didn’t answer (fetch failed)')
          },
        },
      },
      service: null,
    }
    const onAgain = vi.fn()
    const start = vi.fn((step: (s: string) => void) => postProposal(q, SAFE, tx, HASH, OWNER, SIG, step))
    await result({ start, standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), sends: false, onAgain })
    expect(last().phase).toBe('signatures')
    expect(lines()[1].props.error).toBe(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
    expect(last().onResend).toBeTypeOf('function')
    expect(onAgain).not.toHaveBeenCalled()
    lost = false
    await act(async () => (last().onResend as () => void)())
    for (let i = 0; i < 5; i++) await settle()
    expect(start).toHaveBeenCalledTimes(2)
    expect(sentSigs).toEqual([SIG, SIG])
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 }, onResend: undefined })
    expect(onAgain).not.toHaveBeenCalled()

    // confirmation whose answer was lost: same error + resend, never Failed
    lost = true
    const onRefused = vi.fn()
    const confirmStart = vi.fn((step: (s: string) => void) => postConfirmation(q, SAFE, tx, HASH, OWNER, SIG, step))
    await result({ start: confirmStart, standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), sends: false, onRefused })
    expect(last().phase).toBe('signatures')
    expect(lines()[1].props.error).toBe(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
    expect(last().onResend).toBeTypeOf('function')
    expect(onRefused).not.toHaveBeenCalled()

    // explicit 409 refusal by the relayer's queue (kept nothing): Failed with onAgain, no resend
    const q409 = {
      ...q,
      relayer: {
        read: { transaction: async () => ({ safe: SAFE, nonce: 5, safeTxHash: HASH, isExecuted: false, confirmations: [] }) } as never,
        write: {
          propose: async () => {
            throw new ServiceError('The relayer’s queue didn’t take the proposal: HTTP 409: full', 409)
          },
          confirm: async () => {},
        },
      },
    }
    await result({ start: (step) => postProposal(q409, SAFE, tx, HASH, OWNER, SIG, step), standing: async () => ({ phase: 'signatures', have: 1, of: 2 }), sends: false, onAgain })
    expect(last()).toMatchObject({ phase: 'failed', hash: null, onAgain, onResend: undefined })
    expect(last().why).toContain(POST_TEXTS.refused)

    const handIn = await result({ start: async () => {}, standing: async () => ({ phase: 'ready', have: 2, of: 2 }), sends: true })
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 2, of: 2 } })
    await act(async () => (last().onResend as () => void)())
    expect(handIn).toHaveBeenCalledTimes(1)
  })

  it('a lost post whose transaction executes on chain learns Paid or Replaced on its interval or before resending, without calling start again', async () => {
    const DETAILS = `/safe/${CHAIN}/${SAFE}/activity/tx/${HASH}`
    const lostErr = new ServiceError(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
    const nonceChanged = new Error('The Safe nonce changed. Review the transaction again.')
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    try {
      // 1) Interval re-check: stays waiting while still collecting signatures, then learns Paid once executed on chain
      let current: TeamStanding = { phase: 'signatures', have: 1, of: 2 }
      const start1 = vi.fn(async () => {
        if (start1.mock.calls.length === 1) throw lostErr
        throw nonceChanged
      })
      const standing1 = vi.fn(async () => current)
      await result({ start: start1, standing: standing1, sends: false, details: DETAILS, recheck: 100 })
      expect(last().phase).toBe('signatures')
      expect(lines()[1].props.error).toContain(POST_TEXTS.lost)
      expect(last().onResend).toBeTypeOf('function')
      await act(async () => {
        vi.advanceTimersByTime(100)
      })
      for (let i = 0; i < 5; i++) await settle()
      expect(standing1).toHaveBeenCalledTimes(1)
      expect(last().phase).toBe('signatures')
      expect(lines()[1].props.error).toContain(POST_TEXTS.lost)
      expect(last().onResend).toBeTypeOf('function')
      // Co-signer signs and executes the transaction on chain (in a block, then final)
      current = { phase: 'included', block: 7n, transaction: TX, ok: false }
      await act(async () => {
        vi.advanceTimersByTime(100)
      })
      for (let i = 0; i < 5; i++) await settle()
      expect(last()).toMatchObject({ phase: 'included', hash: TX, block: 7n, onResend: undefined })
      expect(last().onCheck).toBeTypeOf('function')
      expect(lines()[1].props.error).toBeNull()
      current = { phase: 'paid', transaction: TX }
      await act(async () => {
        vi.advanceTimersByTime(100)
      })
      for (let i = 0; i < 5; i++) await settle()
      expect(last()).toMatchObject({ phase: 'paid', hash: TX, details: DETAILS, onResend: undefined })
      expect(lines()[1].props.error).toBeNull()
      expect(start1).toHaveBeenCalledTimes(1)

      // 2) Resend clicked before the interval fires after tx is already Paid on chain: resolves to Paid without calling start
      const start2 = vi.fn(async () => {
        if (start2.mock.calls.length === 1) throw lostErr
        throw nonceChanged
      })
      const standing2 = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'paid', transaction: TX }))
      await result({ start: start2, standing: standing2, sends: false, details: DETAILS, recheck: 60_000 })
      expect(last().phase).toBe('signatures')
      expect(last().onResend).toBeTypeOf('function')
      await act(async () => (last().onResend as () => void)())
      for (let i = 0; i < 5; i++) await settle()
      expect(start2).toHaveBeenCalledTimes(1)
      expect(standing2).toHaveBeenCalledTimes(1)
      expect(last()).toMatchObject({ phase: 'paid', hash: TX, details: DETAILS, onResend: undefined })
      expect(lines()[1].props.error).toBeNull()

      // 3) Resend clicked after a different transaction replaced the nonce on chain: resolves to Failed/Replaced without calling start
      const start3 = vi.fn(async () => {
        if (start3.mock.calls.length === 1) throw lostErr
        throw nonceChanged
      })
      const standing3 = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'failed', why: TEAM_TEXTS.replaced }))
      await result({ start: start3, standing: standing3, sends: false, recheck: 60_000 })
      expect(last().onResend).toBeTypeOf('function')
      await act(async () => (last().onResend as () => void)())
      for (let i = 0; i < 5; i++) await settle()
      expect(start3).toHaveBeenCalledTimes(1)
      expect(last()).toMatchObject({ phase: 'failed', hash: null, why: TEAM_TEXTS.replaced, onResend: undefined })
      expect(lines()[1].props.error).toBeNull()
    } finally {
      vi.useRealTimers()
    }
  })

  it('a failed standing read before resend shows the read error without calling start; only RelayerStandingError proceeds to resend', async () => {
    const lostErr = new ServiceError(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
    const rpcErr = new Error('The RPC no longer serves the Safe’s state at block 10.')

    // Non-relayer RPC / history error: surface that read error and do NOT call start again
    const start1 = vi.fn(async () => {
      if (start1.mock.calls.length === 1) throw lostErr
      throw new Error('The Safe nonce changed. Review the transaction again.')
    })
    const standing1 = vi.fn(async (): Promise<TeamStanding> => {
      throw rpcErr
    })
    await result({ start: start1, standing: standing1, sends: false, recheck: 60_000 })
    expect(last().onResend).toBeTypeOf('function')
    await act(async () => (last().onResend as () => void)())
    for (let i = 0; i < 5; i++) await settle()
    expect(start1).toHaveBeenCalledTimes(1)
    expect(standing1).toHaveBeenCalledTimes(1)
    expect(lines()[1].props.error).toBe(rpcErr.message)
    expect(last().onResend).toBeTypeOf('function')

    // RelayerStandingError (only the relayer failed while the nonce is still open): DOES proceed to start
    let standingCalls = 0
    const start2 = vi.fn(async () => {
      if (start2.mock.calls.length === 1) throw lostErr
    })
    const standing2 = vi.fn(async (): Promise<TeamStanding> => {
      standingCalls++
      if (standingCalls === 1) throw new RelayerStandingError(new Error('The relayer didn’t answer.'))
      return { phase: 'signatures', have: 1, of: 2 }
    })
    await result({ start: start2, standing: standing2, sends: false, recheck: 60_000 })
    expect(last().onResend).toBeTypeOf('function')
    await act(async () => (last().onResend as () => void)())
    for (let i = 0; i < 5; i++) await settle()
    expect(start2).toHaveBeenCalledTimes(2)
    expect(standing2).toHaveBeenCalledTimes(2)
    expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 }, onResend: undefined })
    expect(lines()[1].props.error).toBeNull()
  })

  it('resend proceeds when the relayer does not hold the proposal, the nonce is open, and Safe’s service returns 500', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      const local = { chain: PLAY_CHAIN, client: w.chain.ctx().client } as never
      const tx = safeTx({ to: TO, value: 10n ** 16n, nonce: 3n })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx)
      const sig = await PROPOSER.sign({ hash })
      const lostErr = new ServiceError(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
      w.service.failReads = 500
      const start = vi.fn(async () => {
        if (start.mock.calls.length === 1) throw lostErr
        await w.relayer.queue.propose(PLAY_SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })
      })
      await result({
        start,
        standing: () => teamStanding(env2, local, PLAY_SAFE, tx, hash),
        sends: false,
        recheck: 60_000,
      })
      expect(last().phase).toBe('signatures')
      expect(last().onResend).toBeTypeOf('function')
      await act(async () => (last().onResend as () => void)())
      for (let i = 0; i < 10; i++) await settle()
      expect(start).toHaveBeenCalledTimes(2)
      expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 }, onResend: undefined })
      expect(lines()[1].props.error).toBeNull()
    } finally {
      db.close()
    }
  })

  it('a lost post the relayer kept, Safe’s service down: the poll finds this browser’s signature and counts it posted, with no second post', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      const local = { chain: PLAY_CHAIN, client: w.chain.ctx().client } as never
      const tx = safeTx({ to: TO, value: 10n ** 16n, nonce: 3n })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx)
      const signature = await PROPOSER.sign({ hash })
      setKey(db, await crypto.subtle.generateKey({ name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']))
      await writeStrict(db, 'settings', [{ key: `${FLAT_TEAM_VOTE_PREFIX}${PLAY_CHAIN}:${PLAY_SAFE}:${hash}`, value: { registration: HASH, signature } }])
      w.service.failReads = 500
      const start = vi.fn(async () => {
        await w.relayer.queue.propose(PLAY_SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature })
        throw new ServiceError(`The relayer’s queue didn’t answer (fetch failed). ${POST_TEXTS.lost}`)
      })
      await result({
        start,
        standing: () => teamStanding(env2, local, PLAY_SAFE, tx, hash),
        held: () => relayerHoldsVote(env2, PLAY_CHAIN, PLAY_SAFE, PROPOSER.address, hash),
        sends: false,
        recheck: 100,
      })
      expect(last().onResend).toBeTypeOf('function')
      await act(async () => {
        vi.advanceTimersByTime(100)
      })
      for (let i = 0; i < 20; i++) await settle()
      expect(last()).toMatchObject({ phase: 'signatures', signatures: { have: 1, of: 2 }, onResend: undefined })
      expect(lines()[1].props.error).toBeNull()
      expect(start).toHaveBeenCalledTimes(1)
    } finally {
      vi.useRealTimers()
      db.close()
    }
  })

  it('already on its way: followed at once, nothing run', async () => {
    const standing = vi.fn(async (): Promise<TeamStanding> => ({ phase: 'paid', transaction: TX }))
    await result({ standing })
    expect(standing).toHaveBeenCalled()
    expect(last()).toMatchObject({ phase: 'paid', hash: TX })
  })
})

describe('a payment in a block that isn’t final yet', () => {
  it('Paid where its call succeeded, final in a few minutes, read again until it is; back to Sending where a reorganization drops its block; a failed one never Paid', async () => {
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    try {
      const DETAILS = `/safe/${CHAIN}/${SAFE}/activity/tx/${HASH}`
      let now: TeamStanding = { phase: 'included', block: 7n, transaction: TX, ok: true }
      await result({ standing: async () => now, details: DETAILS, recheck: 100 })
      const next = async (s: TeamStanding) => {
        now = s
        await act(async () => void vi.advanceTimersByTime(100))
        for (let i = 0; i < 5; i++) await settle()
      }
      expect(last()).toMatchObject({ phase: 'paid', settling: true, hash: TX, details: DETAILS, onCheck: undefined })
      await next({ phase: 'sending' })
      expect(last()).toMatchObject({ phase: 'sending', settling: undefined, details: undefined })
      await next({ phase: 'included', block: 8n, transaction: TX, ok: false })
      expect(last()).toMatchObject({ phase: 'included', settling: undefined, details: undefined })
      await next({ phase: 'included', block: 9n, transaction: TX, ok: true })
      await next({ phase: 'paid', transaction: TX })
      expect(last()).toMatchObject({ phase: 'paid', settling: undefined })
    } finally {
      vi.useRealTimers()
    }
  })
})

describe('Transaction details', () => {
  it('once Paid, as the wallet records it and its Activity lists it; or Failed on chain; none while it waits for signatures, is sent or in its block, nor where another transaction used its nonce (#336)', async () => {
    const DETAILS = `/safe/${CHAIN}/${SAFE}/activity/tx/${HASH}`
    const why = 'The payment failed and used the nonce. Check the fee before paying again.'
    const at: TeamStanding[] = [{ phase: 'signatures', have: 1, of: 2 }, { phase: 'sending' }, { phase: 'included', block: 7n, transaction: TX, ok: false }, { phase: 'failed', transaction: TX, why }, { phase: 'failed', why: TEAM_TEXTS.replaced }, { phase: 'paid', transaction: TX }]
    for (const s of at) {
      await result({ standing: async () => s, details: DETAILS })
      expect(last()).toMatchObject({ phase: s.phase, details: s.phase === 'paid' || (s.phase === 'failed' && s.transaction) ? DETAILS : undefined })
    }
  })
})

describe('the review of a shared Safe’s queued transaction before Hold to sign', () => {
  it('refuses a delegatecall and a batch before Hold to sign shows, and still offers Hold to sign for a cancel', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      const base = teamActions(env2, PLAY_CHAIN, PLAY_SAFE, PLAY_OWNER)
      const act2 = { ...base, standing: async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }) }
      const app = { env: env2, safeAccount: { owner: PLAY_OWNER }, route: '', go: () => {}, back: () => {}, notify: () => {} }
      const cases = [
        { name: 'delegatecall', tx: safeTx({ to: TO, value: 0n, data: '0x12345678', operation: 1, nonce: 5n }), refused: true },
        { name: 'batch', tx: batchTx([{ to: TO, value: 1n, data: '0x' }, { to: TO, value: 2n, data: '0x' }], 6n), refused: true },
        { name: 'cancel', tx: cancelTx(PLAY_SAFE, 7n), refused: false },
      ]
      for (const c of cases) {
        const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, c.tx)
        const sig = await PROPOSER.sign({ hash })
        const res = await w.relayer.queue.propose(PLAY_SAFE, { ...toService(c.tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })
        expect(res.status, c.name).toBeLessThan(300)
        await act(() => render(null, root as never))
        await act(() =>
          render(
            h(AppContext.Provider, { value: app as never }, h(TxScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE, hash, act: act2 })),
            root as never,
          ),
        )
        for (let i = 0; i < 15; i++) await settle()
        const refEl = root.querySelector('[data-testid="tx-refused"]')
        const holdSign = root.querySelector('[data-testid="hold-sign"]')
        const holdSend = root.querySelector('[data-testid="hold-send"]')
        if (c.refused) {
          expect(refEl?.textContent, c.name).toBe(TEAM_TEXTS.notCall)
          expect(holdSign, c.name).toBeNull()
          expect(holdSend, c.name).toBeNull()
        } else {
          expect(refEl, c.name).toBeNull()
          expect(holdSign, c.name).not.toBeNull()
        }
      }
    } finally {
      db.close()
    }
  })
})

describe('a fee the relayer no longer takes, as ETH’s price moved', () => {
  const ready: TeamStanding = { phase: 'ready', have: 2, of: 2 }

  it('is never held to send again: Review again in its place, which signs nothing; the hold’s run isn’t made twice', async () => {
    const start = vi.fn(async () => {
      throw new FeeMovedError()
    })
    const renew = vi.fn(async () => {})
    let now: TeamStanding = ready
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    try {
      const handIn = await result({ start, standing: async () => now, sends: true, recheck: 100, renew })
      expect(last()).toMatchObject({ phase: 'signatures', unsent: true, onResend: undefined, onAgain: undefined })
      expect(lines()[1].props.error).toBe(TEAM_TEXTS.again)
      await act(async () => (last().onReview as () => void)())
      for (let i = 0; i < 5; i++) await settle()
      expect(renew).toHaveBeenCalledOnce()
      expect([start.mock.calls.length, handIn.mock.calls.length]).toEqual([1, 0])
      // it goes through after all, as the price came back and another signer sent it
      now = { phase: 'paid', transaction: TX }
      await act(async () => void vi.advanceTimersByTime(100))
      for (let i = 0; i < 5; i++) await settle()
      expect(last()).toMatchObject({ phase: 'paid', onReview: undefined })
      expect(lines()[1].props.error).toBeNull()
    } finally {
      vi.useRealTimers()
    }
  })

  it('where it can’t be reviewed again here, it says why alone', async () => {
    await result({ start: async () => Promise.reject(new FeeMovedError()), standing: async () => ready })
    expect(last()).toMatchObject({ onResend: undefined, onReview: undefined })
    expect(lines()[1].props.error).toBe(TEAM_TEXTS.moved)
  })

  it('a queued one: Hold to send, Review again, then its review at the new fee, which says the first still stands and signs only once held', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      const fee = { baseGas: 100_000n, refundReceiver: RELAYER }
      const old = safeTx({ to: TO, value: 10n ** 16n, nonce: 5n, gasPrice: 10n ** 9n, ...fee })
      const tx = safeTx({ to: TO, value: 10n ** 16n, nonce: 5n, gasPrice: 2n * 10n ** 9n, ...fee })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, old)
      const p = { chain: PLAY_CHAIN, safe: PLAY_SAFE, owner: PLAY_OWNER, tx, hash: safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx), threshold: 2 } as unknown as TeamProposal
      const sig = await PROPOSER.sign({ hash })
      expect((await w.relayer.queue.propose(PLAY_SAFE, { ...toService(old), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })).status).toBeLessThan(300)
      const sign = vi.fn(async () => {})
      const propose = vi.fn(async () => {})
      const renew = vi.fn(async () => p)
      const acts = {
        ...teamActions(env2, PLAY_CHAIN, PLAY_SAFE, PLAY_OWNER), sign, propose, renew,
        send: async () => Promise.reject(new FeeMovedError()),
        standing: async (_: unknown, h: string): Promise<TeamStanding> => (h === hash ? ready : { phase: 'signatures', have: 1, of: 2 }),
      }
      const app = { env: env2, safeAccount: { owner: PLAY_OWNER }, route: '', go: () => {}, back: () => {}, notify: () => {} }
      await act(() => render(h(WalletContext.Provider, { value: { env: env2 } as never }, h(AppContext.Provider, { value: app as never }, h(TxScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE, hash, act: acts }))), root as never))
      const until = async (testid: string) => {
        for (const end = Date.now() + 10_000; !root.querySelector(`[data-testid="${testid}"]`) && Date.now() < end; ) await settle()
        return root.querySelector(`[data-testid="${testid}"]`)!
      }
      const hold = async (testid: string) => {
        const b = await until(testid)
        await act(() => void b.dispatchEvent(new DomEvent('keydown', { bubbles: true, key: 'Enter' })))
        await act(() => new Promise<void>((r) => setTimeout(r, Number(b.getAttribute('data-hold-ms')) + 50)))
        for (let i = 0; i < 10; i++) await settle()
      }
      await hold('hold-hand-in')
      expect(last()).toMatchObject({ safeTxHash: hash, onResend: undefined })
      await act(async () => (last().onReview as () => void)())
      expect((await until('again-note')).textContent).toBe(TEAM_TEXTS.both(5n))
      await until('hold-send')
      expect(root.querySelector('[data-testid="tx-hash"]')?.textContent).toBe(p.hash)
      expect(root.querySelector('[data-testid="tx-verified"]')?.textContent).toContain('0 of 2')
      expect(propose).not.toHaveBeenCalled()
      await hold('hold-send')
      expect(propose).toHaveBeenCalledOnce()
      expect((propose.mock.calls as unknown[][])[0][0]).toBe(p)
      expect(sign).not.toHaveBeenCalled()
      expect(last()).toMatchObject({ safeTxHash: p.hash, phase: 'signatures' })
    } finally {
      db.close()
    }
  })
})

describe('opening a shared Safe’s queued transaction', () => {
  it('shows no review of its own while its reads run, then Send’s review at once', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      let release = () => {}
      const gate = new Promise<void>((r) => (release = r))
      const base = teamActions(env2, PLAY_CHAIN, PLAY_SAFE, PLAY_OWNER)
      const act2 = { ...base, standing: async (): Promise<TeamStanding> => (await gate, { phase: 'signatures', have: 1, of: 2 }) }
      const app = { env: env2, safeAccount: { owner: PLAY_OWNER }, route: '', go: () => {}, back: () => {}, notify: () => {} }
      const tx = safeTx({ to: TO, value: 10n ** 16n, data: '0x', operation: 0, nonce: 5n })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx)
      const sig = await PROPOSER.sign({ hash })
      const res = await w.relayer.queue.propose(PLAY_SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })
      expect(res.status).toBeLessThan(300)
      await act(() => render(h(WalletContext.Provider, { value: { env: env2 } as never }, h(AppContext.Provider, { value: app as never }, h(TxScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE, hash, act: act2 }))), root as never))
      for (let i = 0; i < 15; i++) {
        await settle()
        expect(root.querySelector('[data-testid="tx-hash"]'), 'the generic review before the reads end').toBeNull()
      }
      expect(root.querySelector('[data-testid="tx-opening"]')).not.toBeNull()
      release()
      for (let i = 0; i < 15; i++) await settle()
      expect(root.querySelector('[data-testid="tx-opening"]')).toBeNull()
      expect(root.querySelector('[data-testid="send"]')).not.toBeNull()
    } finally {
      db.close()
    }
  })

  it('a transfer to the member’s own signer contract: the recipient checks still say what the address is, beside its name “Your signer”, as Send’s review does', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      const env2 = { db, core: w.core }
      const base = teamActions(env2, PLAY_CHAIN, PLAY_SAFE, PLAY_OWNER)
      const act2 = { ...base, standing: async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }) }
      const app = { env: env2, safeAccount: { owner: PLAY_OWNER }, route: '', go: () => {}, back: () => {}, notify: () => {} }
      const tx = safeTx({ to: PLAY_OWNER, value: 10n ** 16n, data: '0x', operation: 0, nonce: 5n })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx)
      const sig = await PROPOSER.sign({ hash })
      const res = await w.relayer.queue.propose(PLAY_SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })
      expect(res.status).toBeLessThan(300)
      await act(() => render(h(WalletContext.Provider, { value: { env: env2 } as never }, h(AppContext.Provider, { value: app as never }, h(TxScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE, hash, act: act2 }))), root as never))
      for (let i = 0; i < 40 && !root.querySelector('[data-testid="recipient-checks"]'); i++) await settle()
      expect(root.querySelector('[data-testid="review-name"]')?.textContent).toBe('Your signer')
      expect(root.querySelector('[data-testid="recipient-known"]')?.textContent).toBe('This address is your Winterlock signer contract.')
    } finally {
      db.close()
    }
  })

  it('surfaces a joinedSafes read error with Try again instead of silently returning [] or staying stuck on Opening…', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    try {
      await settings(db, w)
      await addSafe(db, PLAY_CHAIN, PLAY_SAFE)
      // Simulate a toggleable IndexedDB failure specifically when reading joinedSafes
      let failRead = true
      const origTx = db.transaction.bind(db)
      vi.spyOn(db, 'transaction').mockImplementation(((stores: string | Iterable<string>, mode?: IDBTransactionMode, opts?: IDBTransactionOptions) => {
        const tx = origTx(stores, mode, opts)
        const origStore = tx.objectStore.bind(tx)
        tx.objectStore = ((name: string) => {
          const store = origStore(name)
          if (name !== 'settings') return store
          const origGet = store.get.bind(store)
          store.get = ((key: IDBValidKey) => {
            if (failRead && key === 'joinedSafes') throw new Error('db read failed')
            return origGet(key)
          }) as typeof store.get
          return store
        }) as typeof tx.objectStore
        return tx
      }) as typeof db.transaction)
      const env2 = { db, core: w.core }
      const app = { env: env2, safeAccount: { owner: PLAY_OWNER }, route: '', go: () => {}, back: () => {}, notify: () => {} }

      // useJoinedSafes / useJoinedOwn never silently turn a read error into []
      const seen: {
        safes: ReturnType<typeof useJoinedSafes>
        own: ReturnType<typeof useJoinedOwn>
        state: ReturnType<typeof useJoinedOwnState> | null
      } = { safes: [], own: null, state: null }
      function Probe() {
        seen.safes = useJoinedSafes()
        seen.own = useJoinedOwn()
        seen.state = useJoinedOwnState()
        return null
      }
      await act(() => render(h(AppContext.Provider, { value: app as never }, h(Probe, {})), root as never))
      for (let i = 0; i < 10; i++) await settle()
      expect(seen.safes).toBeNull()
      expect(seen.own).toBeNull()
      expect(seen.state).toMatchObject({ own: null, error: 'db read failed' })
      failRead = false
      await act(() => seen.state!.retry())
      for (let i = 0; i < 10; i++) await settle()
      expect(seen.safes?.some((s) => s.safe.toLowerCase() === PLAY_SAFE.toLowerCase())).toBe(true)
      expect(seen.own?.accounts.some((a) => a.address.toLowerCase() === PLAY_SAFE.toLowerCase())).toBe(true)
      expect(seen.state!.error).toBeNull()

      // TxScreen shows the read error + Try again (never stuck on Opening…, never silently opening with [])
      failRead = true
      const base = teamActions(env2, PLAY_CHAIN, PLAY_SAFE, PLAY_OWNER)
      const act2 = { ...base, standing: async (): Promise<TeamStanding> => ({ phase: 'signatures', have: 1, of: 2 }) }
      const tx = safeTx({ to: TO, value: 10n ** 16n, data: '0x', operation: 0, nonce: 5n })
      const hash = safeTxHashOf(PLAY_CHAIN, PLAY_SAFE, tx)
      const sig = await PROPOSER.sign({ hash })
      const res = await w.relayer.queue.propose(PLAY_SAFE, { ...toService(tx), contractTransactionHash: hash, sender: PROPOSER.address, signature: sig })
      expect(res.status).toBeLessThan(300)
      await act(() => render(null, root as never))
      await act(() => render(h(WalletContext.Provider, { value: { env: env2 } as never }, h(AppContext.Provider, { value: app as never }, h(TxScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE, hash, act: act2 }))), root as never))
      for (let i = 0; i < 15; i++) await settle()
      expect(root.querySelector('[data-testid="tx-opening"]')).toBeNull()
      expect(root.querySelector('[data-testid="send"]')).toBeNull()
      expect(root.querySelector('[data-testid="error"]')?.textContent).toBe('db read failed')
      const txRetry = root.querySelector('[data-testid="try-again"]')
      expect(txRetry).not.toBeNull()
      failRead = false
      await act(() => txRetry!.click())
      for (let i = 0; i < 15; i++) await settle()
      expect(root.querySelector('[data-testid="error"]')).toBeNull()
      expect(root.querySelector('[data-testid="send"]')).not.toBeNull()

      // FlatSend and TeamSend also surface the error + Try again rather than silently opening Send without own accounts
      const wallet = { owner: PLAY_OWNER, safe: PLAY_SAFE, nonce: 0n, balance: 0n, registration: '0x01' as const }
      for (const node of [
        h(FlatSend, { wallet, chain: PLAY_CHAIN, rest: [] }),
        h(TeamSend, { wallet, chain: PLAY_CHAIN, safe: PLAY_SAFE, rest: [] }),
      ]) {
        failRead = true
        await act(() => render(null, root as never))
        await act(() => render(h(WalletContext.Provider, { value: { env: env2 } as never }, h(AppContext.Provider, { value: app as never }, node)), root as never))
        for (let i = 0; i < 10; i++) await settle()
        expect(root.querySelector('[data-testid="send-list"]')).toBeNull()
        expect(root.querySelector('[data-testid="error"]')?.textContent).toBe('db read failed')
        const btn = root.querySelector('[data-testid="try-again"]')
        expect(btn).not.toBeNull()
        failRead = false
        await act(() => btn!.click())
        for (let i = 0; i < 10; i++) await settle()
        expect(root.querySelector('[data-testid="send-list"]')).not.toBeNull()
      }

      // Activity and Transaction (ActivityDetail) still resolve ENS names when joinedSafes read fails
      failRead = true
      forgetNames()
      w.service.receive(PLAY_SAFE, { from: DAVE, value: 10n ** 16n, hash: TX, at: '2026-12-20T12:00:00Z' })
      await act(() => render(null, root as never))
      await act(() => render(h(AppContext.Provider, { value: app as never }, h(ActivityScreen, { chain: PLAY_CHAIN, safe: PLAY_SAFE })), root as never))
      for (let i = 0; i < 15; i++) await settle()
      const actName = root.querySelector('[data-testid="activity-name"]')
      expect(actName?.textContent).toBe('dave.eth')
      expect(actName?.getAttribute('data-from')).toBe('ens')

      // ActivityDetail ("Transaction" screen) also resolves ENS names independently after a failed joinedSafes read
      forgetNames()
      await act(() => render(null, root as never))
      await act(() =>
        render(
          h(AppContext.Provider, { value: app as never }, h(ActivityDetail, { chain: PLAY_CHAIN, safe: PLAY_SAFE, on: PLAY_CHAIN, id: `i${TX.slice(2)}` })),
          root as never,
        ),
      )
      for (let i = 0; i < 15; i++) await settle()
      const detailName = root.querySelector('[data-testid="activity-detail-name"]')
      expect(detailName?.textContent).toBe('dave.eth')
      expect(detailName?.getAttribute('data-from')).toBe('ens')
    } finally {
      db.close()
    }
  })
})

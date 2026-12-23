// The screen after signing a payment (screens/send-result.tsx; design/components.css, 53): its
// states and the flat wallet's pending screen's test ids (screens/wallet-send.tsx), the line under
// the state, the hash and its explorer, the foot's buttons and its two rows, the way to the details,
// the picture's phase (design/visuals/paid.js, V-44; how it moves: paid-picture.test.ts), and the
// play page's stand-in run and states. The screen is called as a function, its tree walked with the
// frame left out.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { IDBFactory } from 'fake-indexeddb'
import { detailPage } from '../src/lib/activity'
import { openDb, setting } from '../src/lib/db'
import { STAND_IN_KEY, STEP_MS, standInSteps } from '../src/play/catalog-send'
import { STATES } from '../src/play/states'
import { WALLET, network, standIns } from '../src/play/world'
import { RESULT_TEXTS, type ResultPhase, SendResult, type SendResultProps } from '../src/screens/send-result'
import { HoldButton, Screen, ScreenFoot } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: () => {},
  useRef: (v: unknown) => ({ current: v }),
  useId: () => 'id',
  useContext: () => null,
}))

const CHAIN = 11155111
const label = (s: string): Hex => keccak256(toBytes(`send result test: ${s}`))
const BOB = getAddress(`0x${label('bob').slice(26)}`) as Address
const HASH = label('the transaction')
const SAFE_TX = label('the Safe transaction')

type El = { tag: unknown; props: Record<string, any>; kids: (El | string)[] }
function expand(n: any): (El | string)[] {
  if (n == null || typeof n === 'boolean') return []
  if (Array.isArray(n)) return n.flatMap(expand)
  if (typeof n === 'string' || typeof n === 'number') return [String(n)]
  if (n.type === Screen || n.type === ScreenFoot) return [{ tag: n.type === Screen ? 'screen' : 'foot', props: n.props, kids: expand(n.props.children) }]
  if (n.type === HoldButton) return [{ tag: 'hold', props: { ...n.props, 'data-testid': n.props.testid }, kids: [] }]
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

const view = (o: Partial<SendResultProps> = {}) =>
  expand(
    SendResult({
      phase: 'paid',
      amount: { value: parseEther('0.01'), decimals: 18, unit: 'ETH' },
      to: BOB,
      name: 'Bob',
      chain: CHAIN,
      hash: HASH,
      safeTxHash: SAFE_TX,
      block: 21_345_678n,
      home: `/safe/${CHAIN}/0xhome`,
      ...o,
    }),
  )

const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
/** The rules of section 53, from its head to the next section's. */
const section = css.slice(css.indexOf('53. After signing (extension'), css.indexOf('\n   54. '))
const rule = (sel: string) => {
  const at = section.indexOf(`\n${sel} {`)
  expect(at, sel).toBeGreaterThan(0)
  return section.slice(at, section.indexOf('}', at))
}
const DETAILS = detailPage(CHAIN, WALLET, CHAIN, SAFE_TX)
const PHASES: ResultPhase[] = ['signatures', 'sending', 'sent', 'included', 'paid', 'failed']

describe('the states, with the pending screen’s test ids', () => {
  it('Sending: send-pending, pending-kind, the hash as pending-hash, its words without a relayer as before', () => {
    const t = view({ phase: 'sending', onCheck: () => {}, onResend: () => {} })
    expect(els(t)[0].props.testid).toBe('send-pending')
    expect(text(one(t, 'pending-kind'))).toBe('SendingUsually in a block within a minute.')
    expect(one(t, 'pending-kind').props.role).toBe('status')
    expect(one(t, 'pending-hash').props['data-value']).toBe(HASH)
    expect(byId(t, 'check-receipt')).toHaveLength(1)
    expect(one(t, 'retry-payment').tag).toBe('hold')
    expect(byId(t, 'done')).toEqual([])
  })

  it('through a relayer: Sending hands it to the relayer; Sent, its word alone, waits as Sending does, never Paid', () => {
    expect(text(one(view({ phase: 'sending', relayed: true }), 'pending-kind'))).toBe('SendingHanding it to the relayer.')
    const t = view({ phase: 'sent', relayed: true })
    expect(els(t)[0].props.testid).toBe('send-pending')
    expect(text(one(t, 'pending-kind'))).toBe('SentUsually in a block within a minute.')
    expect(els([one(t, 'pending-kind')])[1].props.class).toBe('state-mark state-mark--pending')
    expect(byId(t, 'done')).toEqual([])
    expect(text(one(view({ phase: 'sending', relayed: true, behind: 3n }), 'pending-kind'))).toBe('SendingWaits for the Safe’s transaction at nonce 3 to go first.')
  })

  it('in its block: pending-included and its block, its words with the thousands marked', () => {
    const t = view({ phase: 'included', onCheck: () => {} })
    expect(els(t)[0].props.testid).toBe('send-pending')
    const s = one(t, 'pending-included')
    expect([text(s), s.props['data-block']]).toEqual(['In block 21,345,678Usually final within 15 minutes.', '21345678'])
    expect(byId(t, 'check-receipt')).toHaveLength(1)
    // no resend where the host offers none
    expect(byId(t, 'retry-payment')).toEqual([])
  })

  it('Review again, where the signed fee no longer does: the one primary, in the place of Hold to resend', () => {
    const t = view({ phase: 'signatures', hash: null, signatures: { have: 2, of: 2 }, onReview: () => {} })
    expect(text(one(t, 'review-again'))).toBe('Review again')
    expect(one(t, 'review-again').props.class).toBe('btn btn--primary')
    expect(one(t, 'result-home').props.class).toContain('btn--secondary')
    expect(byId(t, 'retry-payment')).toEqual([])
  })

  it('Paid in a block not final yet: Paid all the same, a quiet line under it says final in a few minutes', () => {
    expect(text(one(view(), 'done'))).toBe('Paid')
    const t = view({ settling: true })
    expect(text(one(t, 'done'))).toBe('PaidFinal in a few minutes.')
    expect(byId(t, 'send-pending')).toHaveLength(0)
  })

  it('Paid: send-result, done with its status and hash, paid-to, Back to Home the one primary', () => {
    const t = view()
    expect(els(t)[0].props.testid).toBe('send-result')
    const done = one(t, 'done')
    expect([text(done), done.props['data-status'], done.props['data-hash']]).toEqual(['Paid', 'paid', HASH])
    const to = one(t, 'paid-to')
    expect([text(to), to.props['data-address']]).toEqual(['toBob', BOB])
    expect(byId(t, 'check-receipt')).toEqual([])
    expect(byId(t, 'pending-hash')).toEqual([])
    expect(one(t, 'result-hash').props['data-value']).toBe(HASH)
    const home = one(t, 'result-home')
    expect([home.props.href, home.props.class, text(home)]).toEqual([`#/safe/${CHAIN}/0xhome`, 'btn btn--primary', 'Back to Home'])
  })

  it('Failed: done failed, why, Try again primary and Home secondary', () => {
    const again = vi.fn()
    const t = view({ phase: 'failed', onAgain: again })
    expect(one(t, 'done').props['data-status']).toBe('failed')
    expect(text(one(t, 'done'))).toBe('FailedNothing was sent.')
    expect(text(one(view({ phase: 'failed', why: 'The relayer refused it.' }), 'done'))).toBe('FailedThe relayer refused it.')
    one(t, 'try-again').props.onClick()
    expect(again).toHaveBeenCalledOnce()
    expect(one(t, 'result-home').props.class).toBe('btn btn--secondary send-result__home')
  })

  it('the recipient’s short address where it has no name; the Safe transaction hash, without the explorer, before a transaction hash', () => {
    const t = view({ phase: 'sending', name: null, hash: null })
    expect(text(one(t, 'result-to'))).toBe(`to${BOB.slice(0, 8)}…${BOB.slice(-6)}`)
    const row = one(t, 'pending-hash')
    expect([row.props['data-value'], text(els([row]).find((e) => e.tag === 'dt')!)]).toEqual([SAFE_TX, RESULT_TEXTS.safeTxHash])
    expect(byId(t, 'result-explorer')).toEqual([])
  })

  it('the explorer’s room stands before there is a transaction hash, hidden from a screen reader, and goes for the link; none on a network without an explorer', () => {
    const room = (t: ReturnType<typeof view>) => els(t).filter((e) => e.props.class === 'send-result__room')
    const waiting = room(view({ phase: 'sending', hash: null }))
    expect(waiting.map((e) => e.props['aria-hidden'])).toEqual(['true'])
    expect(room(view())).toEqual([])
    expect(room(view({ phase: 'sending', hash: null, chain: 31337 }))).toEqual([])
    expect(byId(view({ chain: 31337 }), 'result-explorer')).toEqual([])
  })

  it('while this browser signs it: “Signing it…” under Sending, and “Signing” where the hold only signs, never Sent nor Paid', () => {
    const words = (o: object) => els(view(o)).filter((e) => ['pending-kind', 'pending-signing'].includes(e.props['data-testid'] as string)).map(text)
    expect(words({ phase: 'sending', hash: null, relayed: true, signing: true }).join()).toBe(`${RESULT_TEXTS.sending}${RESULT_TEXTS.signingRelayed}`)
    expect(words({ phase: 'sending', hash: null, signing: true }).join()).toBe(`${RESULT_TEXTS.sending}${RESULT_TEXTS.signingNote}`)
    expect(words({ phase: 'signatures', hash: null, signing: true, signatures: { have: 1, of: 2 } }).join()).toBe(RESULT_TEXTS.signing)
  })

  it('the hash copied whole, and right of it an icon alone, named “View on Etherscan”, to the network’s explorer in a new tab', () => {
    const t = view()
    expect(one(t, 'result-copy-hash').props['data-value']).toBe(HASH)
    const link = one(t, 'result-explorer')
    expect([link.props.href, link.props.target, text(link)]).toEqual([`https://sepolia.etherscan.io/tx/${HASH}`, '_blank', ''])
    expect(link.props['aria-label']).toMatch(/^View on Etherscan/)
    const row = els([one(t, 'result-hash')]).map((e) => e.props['data-testid']).filter(Boolean)
    expect(row.indexOf('result-explorer')).toBeGreaterThan(row.indexOf('result-copy-hash'))
    expect(one(view({ chain: 42161 }), 'result-explorer').props.href).toBe(`https://arbiscan.io/tx/${HASH}`)
    expect(one(view({ chain: 8453 }), 'result-explorer').props['aria-label']).toMatch(/^View on Basescan/)
  })
  it('the line under the state: one line of short words, its room kept under Paid, so nothing moves', () => {
    const notes = PHASES.map((phase) => els(view({ phase, relayed: true, signatures: { have: 1, of: 2 } })).filter((e) => e.props.class === 'send-result__note'))
    expect(notes.map((n) => n.length)).toEqual([1, 1, 1, 1, 1, 1])
    expect(notes.map((n) => text(n[0]))).toEqual(['1 of 2 signatures', 'Handing it to the relayer.', 'Usually in a block within a minute.', 'Usually final within 15 minutes.', '', 'Nothing was sent.'])
    expect(rule('.send-result__note')).toContain('min-height: 1lh;')
  })

  it('Transaction details: secondary, under Back to Home, opening the details Activity opens; none where the host gives none', () => {
    for (const phase of ['sending', 'included', 'paid'] as const) {
      const t = view({ phase, details: DETAILS })
      const d = one(t, 'result-details')
      expect([d.tag, d.props.href, d.props.class, text(d)]).toEqual(['a', `#${DETAILS}`, 'btn btn--secondary send-result__details', 'Transaction details'])
      const foot = els(els(t).filter((e) => e.tag === 'foot' && e.props.testid === 'send-result-foot')).map((e) => e.props['data-testid']).filter(Boolean)
      expect(foot.slice(foot.indexOf('result-home'))).toEqual(['result-home', 'result-details'])
    }
    expect(DETAILS).toBe(`/safe/${CHAIN}/${WALLET}/activity/tx/${SAFE_TX}`)
    expect(byId(view(), 'result-details')).toEqual([])
    // its own row at every width
    expect(rule('.screen-foot > .btn:is(.send-result__details, .send-result__home)')).toContain('flex-basis: 100%;')
  })

  it('the foot keeps its two rows from Sending to Paid or to Failed: the details’ place held by the same button, disabled, never a way to details that aren’t there', () => {
    const rows = (o: Partial<SendResultProps>) => {
      const t = view(o)
      return els(els(t).filter((e) => e.props.testid === 'send-result-foot')).slice(1).filter((e) => e.props['data-testid'] ?? e.props.testid).map((e) => [e.props['data-testid'], /send-result__(details|home)/.test(e.props.class ?? '')])
    }
    const waits = [['result-home', false], ['result-details-later', true]]
    expect(rows({ phase: 'sending' })).toEqual(waits)
    expect(rows({ phase: 'sent' })).toEqual(waits)
    const later = one(view({ phase: 'sent' }), 'result-details-later')
    expect([later.tag, later.props.disabled, later.props.href, text(later)]).toEqual(['button', true, undefined, 'Transaction details'])
    expect(rows({ phase: 'paid', details: DETAILS })).toEqual([['result-home', false], ['result-details', true]])
    // under another button Back to Home takes the second row itself
    expect(rows({ phase: 'included', onCheck: () => {} })).toEqual([['check-receipt', false], ['result-home', true]])
    expect(rows({ phase: 'failed', onAgain: () => {} })).toEqual([['try-again', false], ['result-home', true]])
    // a failure on chain, listed: the two side by side over its details, as before
    expect(rows({ phase: 'failed', onAgain: () => {}, details: DETAILS })).toEqual([['try-again', false], ['result-home', false], ['result-details', true]])
    // Waiting for signatures may stand for days: no place held
    expect(rows({ phase: 'signatures' })).toEqual([['result-home', false]])
  })
})

describe('the picture', () => {
  it('one, over the amount in a stage of its own, hidden from screen readers, at the payment’s phase; in a block with another outcome than Paid it still waits', () => {
    const shown = PHASES.map((phase) => {
      const t = view({ phase })
      expect(els(t)[0].props.data).toEqual({ phase })
      expect(one(t, 'send-result-stage').props['aria-hidden']).toBe('true')
      return els([one(t, 'send-result-stage')]).filter((e) => e.tag === 'canvas').map((e) => e.props['data-phase'])
    })
    expect(shown).toEqual([['signatures'], ['sending'], ['sent'], ['sent'], ['paid'], ['failed']])
    const parts = els(view()).filter((e) => e.props.class === 'send-result')[0].kids.map((k) => (k as El).props.class)
    expect(parts).toEqual(['send-result__stage', 'poster', 'send-result__state', 'tx-facts'])
  })

  it('every class the screen uses is one the design copy’s CSS names, and the blocks’ rules are gone', () => {
    const classes = new Set(
      PHASES.flatMap((phase) => els(view({ phase, details: DETAILS, onAgain: () => {}, onCheck: () => {} }))).flatMap((e) => String(e.props.class ?? '').split(/\s+/).filter(Boolean)),
    )
    expect([...classes].filter((c) => !css.includes(`.${c}`))).toEqual([])
    expect(css).not.toMatch(/paid-art|blocks-swap|blocks-go/)
  })

  it('the stage takes the height the rest leaves free, never none; tighter gaps on a short panel', () => {
    expect(rule('.send-result')).toContain('flex: 1 0 auto;')
    expect(rule('.send-result__stage')).toContain('flex: 1 0 var(--space-9);')
    const short = section.slice(section.indexOf('@media (height < 43.75rem) {'))
    expect(short).toMatch(/\.send-result \{\s*gap: var\(--space-2\);/)
  })
})

describe('the play page', () => {
  it('the stand-in run: Sending, Sent, in its block, Paid; or Sending alone; or no further than Sent; or Sending, then Failed', () => {
    expect(standInSteps(undefined)).toEqual([['sending', 0], ['sent', STEP_MS], ['included', 2 * STEP_MS], ['paid', 3 * STEP_MS]])
    expect(standInSteps('sent')).toEqual([['sending', 0], ['sent', STEP_MS]])
    expect(standInSteps('paid')).toEqual(standInSteps(undefined))
    expect(standInSteps('sending')).toEqual([['sending', 0]])
    expect(standInSteps('failed')).toEqual([['sending', 0], ['failed', STEP_MS]])
  })

  it('a state for Paid, for Sending, for Sent, for a failure and for reduced motion, each from Send’s review; no other picture’s', { timeout: 30_000 }, async () => {
    const ids = ['send-paid-blocks', 'send-sending-blocks', 'send-failed-blocks', 'send-paid-blocks-still', 'send-sent']
    const states = ids.map((id) => STATES.find((s) => s.id === id)!)
    expect(states.every((s) => s && s.route.endsWith('/send/pick/native') && s.seed && s.then)).toBe(true)
    for (const id of ['send-paid-mark', 'send-paid-ridge', 'send-paid-check', 'send-sending', 'send-failed', 'send-paid-still']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
    const seeded = []
    for (const s of states) {
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await s.seed!(db, w)
      seeded.push([(await setting(db, STAND_IN_KEY)) ?? {}, await setting(db, 'send:successLook')])
    }
    expect(seeded).toEqual([
      [{}, undefined],
      [{ end: 'sending' }, undefined],
      [{ end: 'failed' }, undefined],
      [{ still: true }, undefined],
      [{ end: 'sent' }, undefined],
    ])
  })
})

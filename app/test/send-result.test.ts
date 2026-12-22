// The screen after signing a payment (screens/send-result.tsx; design/components.css, 53): its four
// states and the flat wallet's pending screen's test ids (screens/wallet-send.tsx), the line under
// the state, the hash and its explorer, the foot's buttons and the way to the details, the blocks
// (design/visuals/paid.js, V-44) from the moment it is sent to the check or the cross, their times,
// classes and animations in the design copy, the end frame at once with reduced motion, and the play
// page's stand-in run and states. The screen is called as a function, its tree walked with the frame
// left out.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { BEAT, COLS, ROWS, blocksArt } from '../../design/visuals/paid.js'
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
const PHASES: ResultPhase[] = ['sending', 'included', 'paid', 'failed']

describe('the states, with the pending screen’s test ids', () => {
  it('Sending: send-pending, pending-kind, the hash as pending-hash, the blocks waiting', () => {
    const t = view({ phase: 'sending', onCheck: () => {}, onResend: () => {} })
    expect(els(t)[0].props.testid).toBe('send-pending')
    expect(text(one(t, 'pending-kind'))).toBe('SendingUsually in a block within a minute.')
    expect(one(t, 'pending-kind').props.role).toBe('status')
    expect(one(t, 'pending-hash').props['data-value']).toBe(HASH)
    expect(byId(t, 'check-receipt')).toHaveLength(1)
    expect(one(t, 'retry-payment').tag).toBe('hold')
    expect(byId(t, 'done')).toEqual([])
    expect(els([one(t, 'send-result-stage')])[1].props.class).toBe('paid-art is-waiting')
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

  it('Failed: done failed, why, the blocks failed, Try again primary and Home secondary', () => {
    const again = vi.fn()
    const t = view({ phase: 'failed', onAgain: again })
    expect(one(t, 'done').props['data-status']).toBe('failed')
    expect(text(one(t, 'done'))).toBe('FailedNothing was sent.')
    expect(text(one(view({ phase: 'failed', why: 'The relayer refused it.' }), 'done'))).toBe('FailedThe relayer refused it.')
    expect(els([one(t, 'send-result-stage')])[1].props.class).toBe('paid-art is-failed')
    one(t, 'try-again').props.onClick()
    expect(again).toHaveBeenCalledOnce()
    expect(one(t, 'result-home').props.class).toBe('btn btn--secondary')
  })

  it('the recipient’s short address where it has no name; the Safe transaction hash, without the explorer, before a transaction hash', () => {
    const t = view({ phase: 'sending', name: null, hash: null })
    expect(text(one(t, 'result-to'))).toBe(`to${BOB.slice(0, 8)}…${BOB.slice(-6)}`)
    const row = one(t, 'pending-hash')
    expect([row.props['data-value'], text(els([row]).find((e) => e.tag === 'dt')!)]).toEqual([SAFE_TX, RESULT_TEXTS.safeTxHash])
    expect(byId(t, 'result-explorer')).toEqual([])
  })

  it('the hash copied whole, and “View on Etherscan” on the network’s explorer, in a new tab', () => {
    const t = view()
    expect(one(t, 'result-copy-hash').props['data-value']).toBe(HASH)
    const link = one(t, 'result-explorer')
    expect([link.props.href, link.props.target, text(link)]).toEqual([`https://sepolia.etherscan.io/tx/${HASH}`, '_blank', 'View on Etherscan'])
    expect(one(view({ chain: 42161 }), 'result-explorer').props.href).toBe(`https://arbiscan.io/tx/${HASH}`)
    expect(text(one(view({ chain: 8453 }), 'result-explorer'))).toBe('View on Basescan')
  })
  it('the line under the state: one line of short words, its room kept under Paid, so nothing under it moves', () => {
    const notes = PHASES.map((phase) => els([one(view({ phase }), phase === 'sending' ? 'pending-kind' : phase === 'included' ? 'pending-included' : 'done')]).filter((e) => e.props.class === 'send-result__note'))
    expect(notes.map((n) => n.length)).toEqual([1, 1, 1, 1])
    // 194 and 176 px of the 288 at 320 px, measured with the fonts; the line before took two
    expect(notes.map((n) => text(n[0]))).toEqual(['Usually in a block within a minute.', 'Usually final within 15 minutes.', '', 'Nothing was sent.'])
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
    expect(rule('.screen-foot > .btn.send-result__details')).toContain('flex-basis: 100%;')
  })
})

describe('the blocks', () => {
  const cellsOf = (t: (El | string)[]) => els([one(t, 'paid-art')]).filter((e) => String(e.props.class).startsWith('paid-art__cell'))

  it('the one picture, from the moment it is sent, its state on the picture; the test ids stay', () => {
    for (const [phase, end, testid] of [
      ['sending', 'waiting', 'pending-kind'],
      ['included', 'waiting', 'pending-included'],
      ['paid', 'paid', 'done'],
      ['failed', 'failed', 'done'],
    ] as const) {
      const t = view({ phase })
      const art = one(t, 'paid-art')
      expect([art.props.class, art.props['aria-hidden']]).toEqual([`paid-art is-${end}`, 'true'])
      expect(els([one(t, 'send-result-stage')]).filter((e) => String(e.props.class).startsWith('bands'))).toEqual([])
      expect(byId(t, testid)).toHaveLength(1)
      expect(els(t)[0].props.testid).toBe(end === 'waiting' ? 'send-pending' : 'send-result')
      expect(els(t)[0].props.data).toEqual({ phase })
    }
    // no other look: no setting, no other picture's rules or keyframes in the design copy
    expect(css).not.toMatch(/paid-art--(?!short\b)|paid-glow|paid-ring|paid-rise|paid-out|successLook/)
  })

  it('every class the screen uses is one the design copy’s CSS names, and the blocks’ animations are there', () => {
    const classes = new Set(
      PHASES.flatMap((phase) => els(view({ phase, details: DETAILS, onAgain: () => {}, onCheck: () => {} }))).flatMap((e) => String(e.props.class ?? '').split(/\s+/).filter(Boolean)),
    )
    expect([...classes].filter((c) => !css.includes(`.${c}`))).toEqual([])
    for (const k of ['paid-in', 'blocks-swap', 'blocks-go']) {
      expect(section).toContain(`@keyframes ${k} {`)
      expect(section).toMatch(new RegExp(`animation:[^;]*\\b${k}\\b`))
    }
    expect(readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')).toContain('--beat: 340ms;')
    expect(BEAT).toBe(340)
  })

  it('while it waits: a hex and another for each cell, never the same; it fills in a beat and a half and first switches a beat or more after', () => {
    const cells = cellsOf(view({ phase: 'sending' }))
    expect(cells.length).toBe(COLS * ROWS)
    expect([COLS, ROWS]).toEqual([28, 14])
    for (const e of cells) {
      expect([e.props.class, text(e)]).toEqual(['paid-art__cell', ' '])
      expect(e.props['data-h']).toMatch(/^[0-9a-f]$/)
      expect(e.props['data-alt']).toMatch(/^[0-9a-f]$/)
      expect(e.props['data-alt']).not.toBe(e.props['data-h'])
      const [fill, swap] = [Number(e.props.style['--fill']), Number(e.props.style['--swap'])]
      expect(fill).toBeGreaterThanOrEqual(0)
      expect(fill).toBeLessThanOrEqual(1.5 * BEAT)
      expect(swap - fill).toBeGreaterThanOrEqual(BEAT)
      expect(swap - fill).toBeLessThanOrEqual(10 * BEAT)
    }
    // 17 Dec: the front across the field in a beat and a half, where it took three
    expect(Math.max(...blocksArt('waiting').map((c) => c.fill))).toBe(1.5 * BEAT)
    // the same cells, in the same places, from one phase to the next
    const style = ({ props }: El) => [props['data-h'], props['data-alt'], props.style['--fill'], props.style['--swap']]
    for (const phase of ['included', 'paid', 'failed'] as const) expect(cellsOf(view({ phase })).map(style)).toEqual(cells.map(style))
    // a loop of 18 beats, its hex the first half, the other the second: a character changes every 9 beats
    expect(section).toMatch(/@keyframes blocks-swap \{\s*0% \{ content: attr\(data-h\); \}\s*50%, 100% \{ content: attr\(data-alt\); \}\s*\}/)
    const fill = 'paid-in var(--duration) var(--ease) calc(var(--fill) * 1ms) backwards'
    const loop = 'blocks-swap calc(var(--beat) * 18) steps(1) calc(var(--swap) * 1ms - var(--beat) * 9) infinite'
    expect(rule('  .paid-art:not(.is-still) .paid-art__cell[data-h]::before')).toContain(`${fill},\n      ${loop};`)
    // once it ends the same, the loop paused where it is, so a character changes a beat or more after its last switch
    expect(rule('  .paid-art:not(.is-waiting):not(.is-still) .paid-art__cell[data-h]::before')).toContain(`${fill},\n      ${loop} paused,\n      blocks-go`)
    expect(rule('  .paid-art:not(.is-waiting):not(.is-still) .paid-art__cell')).toContain('animation: paid-in var(--paid-go)')
    // only content and colour move, never opacity: 392 cells and no compositor layer each
    const keyframes = (k: string) => section.slice(section.indexOf(`@keyframes ${k} {`), section.indexOf('\n}', section.indexOf(`@keyframes ${k} {`)))
    for (const k of ['paid-in', 'blocks-swap', 'blocks-go']) expect(keyframes(k), k).not.toContain('opacity')
  })

  it('paid: a beat after, the block resolves into the check, in amber, behind a front of a beat and a half (1.0 s, 1.5 before)', () => {
    const cells = cellsOf(view())
    const art = blocksArt('paid')
    expect(cells.map((e) => [text(e), e.props.class === 'paid-art__cell is-amber', e.props.style['--at']])).toEqual(art.map((c) => [c.ch, c.amber, String(c.at)]))
    expect(cells.some((e) => e.props.class.includes('is-danger'))).toBe(false)
    // the check: amber characters on the ramp, the field's left, middle and right rows
    const amber = art.filter((c) => c.amber)
    expect(amber.length).toBeGreaterThan(40)
    expect(amber.every((c) => ' .:-=+*%#'.slice(1).includes(c.ch))).toBe(true)
    expect(art.filter((c) => !c.amber).every((c) => c.ch === ' ')).toBe(true)
    const at = art.map((c) => c.at)
    expect([Math.min(...at), Math.max(...at)]).toEqual([BEAT, BEAT + 1.5 * BEAT])
    expect(rule('.paid-art')).toContain('--paid-go: var(--duration);')
  })

  it('failed: the block dims into the cross in the night’s red, slower, a front of two beats and a beat to dim (1.4 s, 2.4 before); Try again stays', () => {
    const again = vi.fn()
    const t = view({ phase: 'failed', onAgain: again })
    const cells = cellsOf(t)
    const red = cells.map((e) => e.props.class === 'paid-art__cell is-danger')
    expect(cells.some((e) => e.props.class.includes('is-amber'))).toBe(false)
    expect(cells.filter((e, i) => red[i] !== (text(e) !== ' '))).toEqual([])
    // a cross: both diagonals of the square, the same mirrored left to right
    const on = (c: number, r: number) => red[r * COLS + c]
    for (let r = 0; r < ROWS; r++) for (let c = 0; c < COLS; c++) expect(on(c, r), `${c},${r}`).toBe(on(COLS - 1 - c, r))
    expect([on(4, 2), on(13, 6), on(14, 7), on(23, 11), on(1, 7), on(14, 1)]).toEqual([true, true, true, true, false, false])
    const at = blocksArt('failed').map((c) => c.at)
    expect([Math.min(...at), Math.max(...at)]).toEqual([BEAT, BEAT + 2 * BEAT])
    expect(rule('.paid-art__cell.is-danger')).toContain('color: var(--bar-danger);')
    expect(rule('.paid-art.is-failed')).toContain('--paid-go: var(--beat);')
    expect([one(t, 'done').props['data-status'], text(one(t, 'try-again'))]).toEqual(['failed', 'Try again'])
    one(t, 'try-again').props.onClick()
    expect(again).toHaveBeenCalledOnce()
  })

  it('on a short panel, under 700 px tall, the same picture on half the grid, 14 × 7 at the same characters, the gaps a step tighter, so nothing scrolls at 320 × 600 (Q191)', () => {
    for (const [phase, end] of [['sending', 'waiting'], ['included', 'waiting'], ['paid', 'paid'], ['failed', 'failed']] as const) {
      for (const still of [false, true]) {
        const t = view({ phase, still })
        const is = `is-${end}${still ? ' is-still' : ''}`
        // both in the stage, aria-hidden, the full grid first; the design copy shows one
        const arts = els([one(t, 'send-result-stage')]).filter((e) => e.tag === 'p')
        expect(arts.map((e) => [e.props['data-testid'], e.props.class, e.props['aria-hidden']])).toEqual([
          ['paid-art', `paid-art ${is}`, 'true'],
          ['paid-art-short', `paid-art paid-art--short ${is}`, 'true'],
        ])
        const cells = els([arts[1]]).filter((e) => String(e.props.class).startsWith('paid-art__cell'))
        const art = blocksArt(end, COLS / 2, ROWS / 2)
        expect(cells.map((e) => [text(e), e.props.class, e.props['data-h'], e.props['data-alt'], e.props.style['--fill'], e.props.style['--swap'], e.props.style['--at']])).toEqual(
          art.map((c) => [c.ch, c.amber ? 'paid-art__cell is-amber' : c.danger ? 'paid-art__cell is-danger' : 'paid-art__cell', c.hex, c.alt, String(c.fill), String(c.swap), String(c.at)]),
        )
        expect(els([arts[1]]).filter((e) => e.props.class === 'paid-art__row')).toHaveLength(7)
      }
    }
    // drawn anew on 14 × 7: the check in amber, the cross mirrored left to right; the fronts the same beats
    const [waiting, paid, failed] = (['waiting', 'paid', 'failed'] as const).map((end) => blocksArt(end, 14, 7))
    expect([waiting.length, paid.filter((c) => c.amber).length > 10, failed.filter((c) => c.danger).length > 10]).toEqual([98, true, true])
    for (let r = 0; r < 7; r++) for (let c = 0; c < 14; c++) expect(failed[r * 14 + c].danger, `${c},${r}`).toBe(failed[r * 14 + 13 - c].danger)
    expect(waiting.every((c) => c.hex !== c.alt && c.ch === ' ')).toBe(true)
    expect([Math.max(...waiting.map((c) => c.fill)), Math.max(...paid.map((c) => c.at)), Math.max(...failed.map((c) => c.at))]).toEqual([1.5 * BEAT, 2.5 * BEAT, 3 * BEAT])
    // the full grid as before
    expect(blocksArt('paid', COLS, ROWS)).toEqual(blocksArt('paid'))
    // the design copy: the short picture hidden on a tall panel, the stage 14 rows tall
    expect(rule('.send-result__stage > .paid-art--short')).toContain('display: none;')
    expect(rule('.send-result__stage')).toContain('height: calc(14 * var(--leading-tight) * var(--text-glyph-fine));')
    // under 700 px tall: the short picture alone, the stage 7 rows tall, the column's gaps and the facts' padding 8 px
    const open = section.indexOf('@media (height < 43.75rem) {')
    expect(open).toBeGreaterThan(0)
    const short = section.slice(open, section.indexOf('\n}', open))
    const inShort = (sel: string) => {
      const at = short.indexOf(`\n  ${sel} {`)
      expect(at, sel).toBeGreaterThan(0)
      return short.slice(at, short.indexOf('}', at))
    }
    expect(inShort('.send-result')).toContain('gap: var(--space-2);')
    expect(inShort('.send-result__stage')).toContain('height: calc(7 * var(--leading-tight) * var(--text-glyph-fine));')
    expect(inShort('.send-result__stage > .paid-art:not(.paid-art--short)')).toContain('display: none;')
    expect(inShort('.send-result__stage > .paid-art--short')).toContain('display: block;')
    expect(inShort('.send-result .tx-facts__group')).toContain('padding-block: var(--space-2);')
    expect(short).not.toContain('animation')
  })

  it('with reduced motion, or still: a still block while it waits, the check or the cross at once', () => {
    // each rule that animates sits in the one block for no preference, each selector :not(.is-still)
    const open = section.indexOf('@media (prefers-reduced-motion: no-preference) {')
    expect(open).toBeGreaterThan(0)
    let depth = 0
    let end = open
    for (let i = section.indexOf('{', open); i < section.length; i++) {
      if (section[i] === '{') depth++
      if (section[i] === '}' && --depth === 0) {
        end = i
        break
      }
    }
    const block = section.slice(open, end)
    expect(section.slice(0, open) + section.slice(end)).not.toMatch(/animation:/)
    const selectors = [...block.matchAll(/\n {2}([^{}\n][^{}]*)\{/g)].map((m) => m[1].trim())
    expect(selectors.length).toBe(3)
    for (const sel of selectors) expect(sel).toContain(':not(.is-still)')
    // the keyframes start from their first frame and end on the element's own style: the end frame
    expect(section).toMatch(/@keyframes paid-in \{\s*from \{ color: transparent; \}\s*\}/)
    expect(section).toMatch(/@keyframes blocks-go \{\s*from \{ color: var\(--text-muted\); \}\s*\}/)
    // what shows without an animation: the hex while it waits, then the check's or the cross's characters alone
    expect(rule('.paid-art__cell[data-h]::before')).toContain('content: attr(data-h);')
    expect(rule('.paid-art:not(.is-waiting) .paid-art__cell::before')).toContain('color: transparent;')
    for (const [phase, end] of [['sending', 'waiting'], ['paid', 'paid'], ['failed', 'failed']] as const) {
      expect(one(view({ phase, still: true }), 'paid-art').props.class).toBe(`paid-art is-${end} is-still`)
    }
    expect(one(view(), 'paid-art').props.class).not.toContain('is-still')
  })
})

describe('the play page', () => {
  it('the stand-in run: Sending, in its block, Paid; or Sending alone; or Sending, then Failed', () => {
    expect(standInSteps(undefined)).toEqual([['sending', 0], ['included', STEP_MS], ['paid', 2 * STEP_MS]])
    expect(standInSteps('paid')).toEqual(standInSteps(undefined))
    expect(standInSteps('sending')).toEqual([['sending', 0]])
    expect(standInSteps('failed')).toEqual([['sending', 0], ['failed', STEP_MS]])
  })

  it('a state for Paid, for Sending, for a failure and for reduced motion, each from Send’s review; no other picture’s', { timeout: 30_000 }, async () => {
    const ids = ['send-paid-blocks', 'send-sending-blocks', 'send-failed-blocks', 'send-paid-blocks-still']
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
    ])
  })
})

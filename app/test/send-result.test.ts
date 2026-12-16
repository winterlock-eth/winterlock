// The screen after signing a payment (screens/send-result.tsx; design/components.css, 53): its four
// states and the flat wallet's pending screen's test ids (screens/wallet-send.tsx), the hash and its
// explorer, the foot's buttons, the four paid pictures (design/visuals/paid.js, V-44), the blocks
// from the moment it is sent to the check or the cross, their classes and animations in the design
// copy, the end frame at once with reduced motion, the setting that picks the picture, and the play
// page's stand-in run and states. The screen is called as a function, its tree walked with the frame
// left out.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { COLS, ROWS, blocksArt, paidArt } from '../../design/visuals/paid.js'
import { IDBFactory } from 'fake-indexeddb'
import { openDb, putSetting, setting } from '../src/lib/db'
import { STAND_IN_KEY, STEP_MS, standInSteps } from '../src/play/catalog-send'
import { STATES } from '../src/play/states'
import { network, standIns } from '../src/play/world'
import { RESULT_TEXTS, type ResultPhase, SUCCESS_LOOKS, SUCCESS_LOOK_KEY, SendResult, type SendResultProps, successLook } from '../src/screens/send-result'
import { HoldButton, Screen, ScreenFoot } from '../src/ui'
import { freshDb } from './helpers'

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
      look: 'mark',
      home: `/safe/${CHAIN}/0xhome`,
      ...o,
    }),
  )

const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
/** The rules of section 53, from its head to the file's end. */
const section = css.slice(css.indexOf('53. After signing (extension'))

describe('the states, with the pending screen’s test ids', () => {
  it('Sending: send-pending, pending-kind, the hash as pending-hash, the bands’ light', () => {
    const t = view({ phase: 'sending', onCheck: () => {}, onResend: () => {} })
    expect(els(t)[0].props.testid).toBe('send-pending')
    expect(text(one(t, 'pending-kind'))).toBe('SendingWaiting for a block, usually under a minute.')
    expect(one(t, 'pending-kind').props.role).toBe('status')
    expect(one(t, 'pending-hash').props['data-value']).toBe(HASH)
    expect(byId(t, 'check-receipt')).toHaveLength(1)
    expect(one(t, 'retry-payment').tag).toBe('hold')
    expect(byId(t, 'done')).toEqual([])
    expect(els([one(t, 'send-result-stage')]).map((e) => String(e.props.class)).filter((c) => c.startsWith('bands'))[0]).toBe('bands bands--loading')
  })

  it('in its block: pending-included and its block, its words with the thousands marked', () => {
    const t = view({ phase: 'included', onCheck: () => {} })
    expect(els(t)[0].props.testid).toBe('send-pending')
    const s = one(t, 'pending-included')
    expect([text(s), s.props['data-block']]).toEqual(['In block 21,345,678Waiting for the network to confirm it, usually within 15 minutes.', '21345678'])
    expect(byId(t, 'check-receipt')).toHaveLength(1)
    // no resend where the host offers none
    expect(byId(t, 'retry-payment')).toEqual([])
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

  it('Failed: done failed, why, the bands flat, Try again primary and Home secondary', () => {
    const again = vi.fn()
    const t = view({ phase: 'failed', onAgain: again })
    expect(one(t, 'done').props['data-status']).toBe('failed')
    expect(text(one(t, 'done'))).toBe('FailedNothing was sent.')
    expect(text(one(view({ phase: 'failed', why: 'The relayer refused it.' }), 'done'))).toBe('FailedThe relayer refused it.')
    expect(els([one(t, 'send-result-stage')]).map((e) => String(e.props.class)).filter((c) => c.startsWith('bands'))[0]).toBe('bands bands--failed')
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
})

describe('the paid pictures', () => {
  it('the mark and the check: a grid of 28 × 14, the cell of light and the check in amber, every change on the beat', () => {
    for (const look of ['mark', 'check'] as const) {
      const cells = paidArt(look)
      expect([COLS, ROWS, cells.length]).toEqual([28, 14, 28 * 14])
      expect(cells.some((c) => c.amber)).toBe(true)
      // the last change at four beats; the mark's ring then runs 1.45 s
      expect(Math.max(...cells.map((c) => c.at))).toBeLessThanOrEqual(4 * 340)
    }
    const mark = paidArt('mark').filter((c) => c.ch !== ' ')
    // the ring comes after the mark is whole, a character at a time once: never 3 changes a second
    expect(Math.min(...mark.map((c) => c.ring!))).toBeGreaterThanOrEqual(5 * 340)
    expect(Math.max(...mark.map((c) => c.ring!))).toBe(5 * 340 + 1450)
    for (const c of mark) expect(c.ring! - c.at).toBeGreaterThanOrEqual(340)
    const check = paidArt('check')
    expect(check.every((c) => /^[0-9a-f]$/.test(c.hex ?? ''))).toBe(true)
    expect(check.filter((c) => c.amber).every((c) => c.ch !== ' ')).toBe(true)
  })

  it('each look renders its picture once paid, the cells’ times in --at and --ring', () => {
    for (const look of SUCCESS_LOOKS) {
      const art = one(view({ look }), 'paid-art')
      expect([art.props['data-look'], art.props['aria-hidden']]).toEqual([look, 'true'])
    }
    const cells = els([one(view(), 'paid-art')]).filter((e) => e.props.class?.startsWith('paid-art__cell'))
    expect(cells.length).toBe(paidArt('mark').filter((c) => c.ch !== ' ').length)
    expect(cells.filter((e) => e.props.class === 'paid-art__cell is-amber').length).toBeGreaterThan(0)
    expect(cells.every((e) => typeof e.props.style['--at'] === 'string' && typeof e.props.style['--ring'] === 'string')).toBe(true)
    const hex = els([one(view({ look: 'check' }), 'paid-art')]).filter((e) => e.props.class?.startsWith('paid-art__cell'))
    expect(hex.length).toBe(28 * 14)
    expect(hex.every((e) => /^[0-9a-f]$/.test(e.props['data-h']))).toBe(true)
    // none while it waits or after a failure
    for (const phase of ['sending', 'included', 'failed'] as ResultPhase[]) expect(byId(view({ phase }), 'paid-art')).toEqual([])
  })

  it('every class the screen uses is one the design copy’s CSS names, and the pictures’ animations are there', () => {
    const classes = new Set(
      [
        ...SUCCESS_LOOKS.map((look) => view({ look })),
        view({ phase: 'sending', onCheck: () => {} }),
        view({ phase: 'failed', onAgain: () => {} }),
        view({ look: 'blocks', phase: 'sending', onCheck: () => {} }),
        view({ look: 'blocks', phase: 'failed', onAgain: () => {} }),
      ].flatMap((t) => els(t).flatMap((e) => String(e.props.class ?? '').split(/\s+/).filter(Boolean))),
    )
    expect([...classes].filter((c) => !css.includes(`.${c}`))).toEqual([])
    for (const k of ['paid-in', 'paid-out', 'paid-ring', 'paid-rise', 'blocks-swap', 'blocks-go']) {
      expect(section).toContain(`@keyframes ${k} {`)
      expect(section).toMatch(new RegExp(`animation:[^;]*\\b${k}\\b`))
    }
    expect(readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')).toContain('--beat: 340ms;')
  })

  it('with reduced motion, or still, the end frame at once: every animation only where motion is welcome and not still', () => {
    // each rule that animates a picture sits in the one block for no preference, each selector :not(.is-still)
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
    const outside = section.slice(0, open) + section.slice(end)
    expect(outside).not.toMatch(/animation:/)
    const selectors = [...block.matchAll(/\n {2}([^{}\n][^{}]*)\{/g)].map((m) => m[1].trim())
    expect(selectors.length).toBe(8)
    for (const s of selectors) expect(s).toContain(':not(.is-still)')
    // the keyframes start from their first frame and end on the element's own style: the end frame
    expect(section).toMatch(/@keyframes paid-in \{\s*from \{ color: transparent; \}\s*\}/)
    expect(section).toMatch(/@keyframes paid-out \{\s*from \{ opacity: 1; \}\s*\}/)
    expect(section).toMatch(/@keyframes paid-rise \{[^}]*\}[^}]*\}\s*100% \{ transform: none; \}/)
    expect(section).toMatch(/@keyframes blocks-go \{\s*from \{ color: var\(--text-muted\); \}\s*\}/)
    // still: the class on the picture, in each look
    for (const look of SUCCESS_LOOKS) expect(one(view({ look, still: true }), 'paid-art').props.class).toMatch(/ is-still$/)
    expect(one(view(), 'paid-art').props.class).not.toContain('is-still')
  })

  it('the setting send:successLook picks the picture, the mark where none or an unknown one is set', async () => {
    const { db } = await freshDb()
    expect(await successLook(db)).toBe('mark')
    await putSetting(db, SUCCESS_LOOK_KEY, 'check')
    expect(await successLook(db)).toBe('check')
    await putSetting(db, SUCCESS_LOOK_KEY, 'blocks')
    expect(await successLook(db)).toBe('blocks')
    await putSetting(db, SUCCESS_LOOK_KEY, 'confetti')
    expect(await successLook(db)).toBe('mark')
  })
})

describe('the blocks', () => {
  const cellsOf = (t: (El | string)[]) => els([one(t, 'paid-art')]).filter((e) => String(e.props.class).startsWith('paid-art__cell'))
  const rule = (sel: string) => {
    const at = section.indexOf(`\n${sel} {`)
    expect(at, sel).toBeGreaterThan(0)
    return section.slice(at, section.indexOf('}', at))
  }

  it('from the moment it is sent, in place of the bands, its state on the picture; the test ids stay', () => {
    for (const [phase, end, testid] of [
      ['sending', 'waiting', 'pending-kind'],
      ['included', 'waiting', 'pending-included'],
      ['paid', 'paid', 'done'],
      ['failed', 'failed', 'done'],
    ] as const) {
      const t = view({ look: 'blocks', phase })
      const art = one(t, 'paid-art')
      expect([art.props.class, art.props['data-look'], art.props['aria-hidden']]).toEqual([`paid-art paid-art--blocks is-${end}`, 'blocks', 'true'])
      expect(els([one(t, 'send-result-stage')]).filter((e) => String(e.props.class).startsWith('bands'))).toEqual([])
      expect(byId(t, testid)).toHaveLength(1)
      expect(els(t)[0].props.testid).toBe(end === 'waiting' ? 'send-pending' : 'send-result')
    }
  })

  it('while it waits: the check’s hex and another for each cell, never the same; it fills in three beats and first switches a beat or more after', () => {
    const cells = cellsOf(view({ look: 'blocks', phase: 'sending' }))
    expect(cells.length).toBe(COLS * ROWS)
    expect(cells.map((e) => e.props['data-h'])).toEqual(paidArt('check').map((c) => c.hex))
    for (const e of cells) {
      expect([e.props.class, text(e)]).toEqual(['paid-art__cell', ' '])
      expect(e.props['data-alt']).toMatch(/^[0-9a-f]$/)
      expect(e.props['data-alt']).not.toBe(e.props['data-h'])
      const [fill, swap] = [Number(e.props.style['--fill']), Number(e.props.style['--swap'])]
      expect(fill).toBeGreaterThanOrEqual(0)
      expect(fill).toBeLessThanOrEqual(3 * 340)
      expect(swap - fill).toBeGreaterThanOrEqual(340)
    }
    // the same cells, in the same places, from one phase to the next
    expect(cellsOf(view({ look: 'blocks', phase: 'included' })).map((e) => e.props.style)).toEqual(cells.map((e) => e.props.style))
    // a loop of 18 beats, its hex the first half, the other the second: a character changes every 9 beats
    expect(section).toMatch(/@keyframes blocks-swap \{\s*0% \{ content: attr\(data-h\); \}\s*50%, 100% \{ content: attr\(data-alt\); \}\s*\}/)
    const fill = 'paid-in var(--duration) var(--ease) calc(var(--fill) * 1ms) backwards'
    const loop = 'blocks-swap calc(var(--beat) * 18) steps(1) calc(var(--swap) * 1ms - var(--beat) * 9) infinite'
    expect(rule('  .paid-art--blocks:not(.is-still) .paid-art__cell[data-h]::before')).toContain(`${fill},\n      ${loop};`)
    // once it ends the same, the loop paused where it is, so a character changes a beat or more after its last switch
    expect(rule('  .paid-art--blocks:not(.is-waiting):not(.is-still) .paid-art__cell[data-h]::before')).toContain(`${fill},\n      ${loop} paused,\n      blocks-go`)
    // the cell waits still, so its character starts at the end
    expect(rule('  .paid-art--blocks:not(.is-still) .paid-art__cell')).toContain('animation: none;')
    expect(rule('  .paid-art--blocks:not(.is-waiting):not(.is-still) .paid-art__cell')).toContain('animation: paid-in var(--paid-go)')
    // only content and colour move, never opacity: 392 cells and no compositor layer each
    const keyframes = (k: string) => section.slice(section.indexOf(`@keyframes ${k} {`), section.indexOf('\n}', section.indexOf(`@keyframes ${k} {`)))
    for (const k of ['paid-in', 'blocks-swap', 'blocks-go']) expect(keyframes(k), k).not.toContain('opacity')
    expect(Math.min(...blocksArt('paid').map((c) => c.at))).toBeGreaterThanOrEqual(340)
    expect(Math.min(...blocksArt('failed').map((c) => c.at))).toBeGreaterThanOrEqual(340)
  })

  it('paid: the block resolves into the check’s end frame, in amber', () => {
    const cells = cellsOf(view({ look: 'blocks' }))
    const check = paidArt('check')
    expect(cells.map((e) => [text(e), e.props.class === 'paid-art__cell is-amber', e.props['data-h'], e.props.style['--at']])).toEqual(
      check.map((c) => [c.ch, c.amber, c.hex, String(c.at)]),
    )
    expect(cells.some((e) => e.props.class.includes('is-danger'))).toBe(false)
  })

  it('failed: the block dims into the cross in the night’s red, slower; Try again stays', () => {
    const again = vi.fn()
    const t = view({ look: 'blocks', phase: 'failed', onAgain: again })
    const cells = cellsOf(t)
    const red = cells.map((e) => e.props.class === 'paid-art__cell is-danger')
    expect(cells.some((e) => e.props.class.includes('is-amber'))).toBe(false)
    expect(cells.filter((e, i) => red[i] !== (text(e) !== ' '))).toEqual([])
    // a cross: both diagonals of the square, the same mirrored left to right
    const at = (c: number, r: number) => red[r * COLS + c]
    for (let r = 0; r < ROWS; r++) for (let c = 0; c < COLS; c++) expect(at(c, r), `${c},${r}`).toBe(at(COLS - 1 - c, r))
    expect([at(4, 2), at(13, 6), at(14, 7), at(23, 11), at(1, 7), at(14, 1)]).toEqual([true, true, true, true, false, false])
    expect(Math.max(...blocksArt('failed').map((c) => c.at))).toBe(340 + 4 * 340)
    expect(rule('.paid-art__cell.is-danger')).toContain('color: var(--bar-danger);')
    expect(rule('.paid-art--blocks.is-failed')).toContain('--paid-go: calc(var(--beat) * 2);')
    expect([one(t, 'done').props['data-status'], text(one(t, 'try-again'))]).toEqual(['failed', 'Try again'])
    one(t, 'try-again').props.onClick()
    expect(again).toHaveBeenCalledOnce()
  })

  it('with reduced motion, or still: a still block while it waits, the check or the cross at once', () => {
    // no animation outside the block for no preference (above); what shows without one:
    expect(rule('.paid-art--blocks .paid-art__cell[data-h]::before')).toContain('opacity: 1;')
    expect(rule('.paid-art--blocks:not(.is-waiting) .paid-art__cell::before')).toContain('color: transparent;')
    for (const [phase, end] of [['sending', 'waiting'], ['paid', 'paid'], ['failed', 'failed']] as const) {
      expect(one(view({ look: 'blocks', phase, still: true }), 'paid-art').props.class).toBe(`paid-art paid-art--blocks is-${end} is-still`)
    }
  })
})

describe('the play page', () => {
  it('the stand-in run: Sending, in its block, Paid; or Sending alone; or Sending, then Failed', () => {
    expect(standInSteps(undefined)).toEqual([['sending', 0], ['included', STEP_MS], ['paid', 2 * STEP_MS]])
    expect(standInSteps('paid')).toEqual(standInSteps(undefined))
    expect(standInSteps('sending')).toEqual([['sending', 0]])
    expect(standInSteps('failed')).toEqual([['sending', 0], ['failed', STEP_MS]])
  })

  it('a state for each picture, for Sending, for a failure and for reduced motion, the blocks’ too, each from Send’s review', { timeout: 30_000 }, async () => {
    const ids = ['send-paid-mark', 'send-paid-ridge', 'send-paid-check', 'send-sending', 'send-failed', 'send-paid-still', 'send-paid-blocks', 'send-sending-blocks', 'send-failed-blocks', 'send-paid-blocks-still']
    const states = ids.map((id) => STATES.find((s) => s.id === id)!)
    expect(states.every((s) => s && s.route.endsWith('/send/pick/native') && s.seed && s.then)).toBe(true)
    const seeded = []
    for (const s of states) {
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await s.seed!(db, w)
      seeded.push([await successLook(db), (await setting(db, STAND_IN_KEY)) ?? {}])
    }
    expect(seeded).toEqual([
      ['mark', {}],
      ['ridge', {}],
      ['check', {}],
      ['mark', { end: 'sending' }],
      ['mark', { end: 'failed' }],
      ['mark', { still: true }],
      ['blocks', {}],
      ['blocks', { end: 'sending' }],
      ['blocks', { end: 'failed' }],
      ['blocks', { still: true }],
    ])
  })
})

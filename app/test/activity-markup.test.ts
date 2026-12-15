// Activity's rows against the design copy's rules (design/components.css, 39), in every look: the
// markup carries only classes the CSS names, every class section 39 styles a row with turns up in a
// row, every <svg> in a row has its size from a rule, the kind's icon stands on the title's line at
// its size, every mark in the art is one size, the amount stands on the title's line and a swap on
// one line with a small arrow. Nothing here lays anything out: the rows are called as functions and
// their trees walked, and the CSS is read as text, rule by rule.

import { readFileSync } from 'node:fs'
import { type Address, getAddress, keccak256, parseEther, parseUnits, toBytes } from 'viem'
import { describe, expect, it } from 'vitest'
import { ACTIVITY_LOOKS, type ActivityEntry, type PendingEntry } from '../src/lib/activity'
import { type RowModel, Row, pastRow, waitingRow } from '../src/screens/activity'

const CHAIN = 1
const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`activity markup: ${s}`)).slice(26)}`)
const USDC = getAddress('0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48')
const WETH = getAddress('0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2')
const FROST = addr('frost')
const CAROL = addr('carol')
const DAPP = addr('dapp')
const YOU = addr('your signer')
const ETH = (v: string) => ({ value: parseEther(v), decimals: 18, symbol: 'ETH', token: null })
const usdc = (v: string) => ({ value: parseUnits(v, 6), decimals: 6, symbol: 'USDC', token: USDC })
const weth = (v: string) => ({ value: parseEther(v), decimals: 18, symbol: 'WETH', token: WETH })
const frost = (v: string) => ({ value: parseEther(v), decimals: 18, symbol: 'FROST', token: FROST })

const past = (e: Partial<ActivityEntry> & Pick<ActivityEntry, 'kind'>): ActivityEntry => ({ id: e.kind + Math.random(), amount: null, party: null, at: Date.UTC(2026, 11, 15, 11, 21), hash: '0x01' as const, explorer: 'https://etherscan.io/tx/0x01', ok: true, ...e })
const waiting = (p: Partial<PendingEntry> & Pick<PendingEntry, 'kind'>): PendingEntry => ({ id: '0x02', amount: null, party: null, signed: 1, of: 2, broken: false, ...p })

/** A row of every kind each look draws: in and out with their logos, a letter disc, a name, a
 * party alone, your own signer, a failed call, a swap of two coins and one from ETH's disc, what
 * else moved, a long amount, a row with nothing moved and no party, and what waits. */
const ROWS: { name: string; r: RowModel; named?: boolean }[] = [
  { name: 'received from a name', r: pastRow(past({ kind: 'received', amount: usdc('1234.56'), party: CAROL })), named: true },
  { name: 'sent, a short address', r: pastRow(past({ kind: 'sent', amount: ETH('0.08'), party: CAROL })) },
  { name: 'a letter disc', r: pastRow(past({ kind: 'received', amount: frost('1500'), party: DAPP })) },
  { name: 'a long amount', r: pastRow(past({ kind: 'received', amount: frost('1234567890'), party: DAPP })) },
  { name: 'a call that moved nothing', r: pastRow(past({ kind: 'call', party: DAPP })) },
  { name: 'a failed call', r: pastRow(past({ kind: 'call', amount: ETH('0.01'), party: DAPP, ok: false })) },
  { name: 'your signer added', r: pastRow(past({ kind: 'signers', change: 'add', party: YOU })) },
  { name: 'a swap of two coins', r: pastRow(past({ kind: 'call', party: DAPP, swap: { out: usdc('41.86'), in: weth('0.0278') } })) },
  { name: 'a swap from ETH', r: pastRow(past({ kind: 'call', party: DAPP, swap: { out: ETH('0.05'), in: usdc('160.12') } })) },
  { name: 'what else moved', r: pastRow(past({ kind: 'call', amount: ETH('0.02'), moved: [{ ...usdc('5'), way: 'in' }, { ...frost('3'), way: 'out' }], party: DAPP })) },
  { name: 'nothing moved and no party', r: pastRow(past({ kind: 'other', change: 'settings' })) },
  { name: 'waiting to send', r: waitingRow(waiting({ kind: 'sent', amount: ETH('0.25'), party: CAROL }), `/safe/${CHAIN}/${CAROL}`), named: true },
  { name: 'waiting, a call', r: waitingRow(waiting({ kind: 'call', party: DAPP }), `/safe/${CHAIN}/${CAROL}`) },
]

/** An element of a row, its function components called. */
interface El {
  tag: string
  cls: string[]
  props: Record<string, unknown>
  kids: (El | string)[]
  parent: El | null
}

function expand(n: unknown, parent: El | null): (El | string)[] {
  if (n == null || typeof n === 'boolean') return []
  if (typeof n === 'string' || typeof n === 'number') return [String(n)]
  if (Array.isArray(n)) return n.flatMap((c) => expand(c, parent))
  const { type, props } = n as { type: unknown; props: Record<string, unknown> }
  if (typeof type === 'function') return expand((type as (p: unknown) => unknown)(props), parent)
  const el: El = { tag: String(type), cls: String(props.class ?? '').split(' ').filter(Boolean), props, kids: [], parent }
  el.kids = expand(props.children, el)
  return [el]
}

const rowOf = (r: RowModel, look: (typeof ACTIVITY_LOOKS)[number], named = false) =>
  expand(Row({ r, look, chain: CHAIN, you: YOU, name: named ? { name: 'Carol', from: 'book' } : null }), null)[0] as El
const all = (el: El): El[] => [el, ...el.kids.flatMap((k) => (typeof k === 'string' ? [] : all(k)))]
const text = (el: El | string): string => (typeof el === 'string' ? el : el.kids.map(text).join(''))
const find = (el: El, cls: string) => all(el).find((e) => e.cls.includes(cls))

// The design copy, its comments out, as rules: each selector with its declarations; base.css
// beside it for what every page has (.sr-only).
const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const BASE = readFileSync(new URL('../../design/base.css', import.meta.url), 'utf8')
const bare = (BASE + CSS).replace(/\/\*[\s\S]*?\*\//g, '')
const RULES = [...bare.matchAll(/([^{}@;]+)\{([^{}]*)\}/g)].flatMap(([, sel, body]) =>
  sel
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean)
    .map((s) => ({ sel: s, decls: Object.fromEntries([...body.matchAll(/([\w-]+)\s*:\s*([^;]+);?/g)].map(([, k, v]) => [k, v.trim()])) })),
)
const NAMED = new Set(RULES.flatMap((r) => [...r.sel.matchAll(/\.([\w-]+)/g)].map((m) => m[1])))
/** Section 39 alone, from its heading's comment to the next section's: where its looks are told. */
const SECTION = CSS.slice(CSS.indexOf('/* ====', CSS.indexOf('\n   39. Activity (') - 200), CSS.indexOf('\n   40. Address pictures ('))
const SECTION_NAMED = new Set([...SECTION.replace(/\/\*[\s\S]*?\*\//g, '').matchAll(/\.([\w-]+)/g)].map((m) => m[1]))
const rule = (sel: string) => {
  const r = RULES.filter((x) => x.sel === sel)
  expect(r.length, sel).toBeGreaterThan(0)
  return Object.assign({}, ...r.map((x) => x.decls)) as Record<string, string>
}

describe('Activity’s rows against the design copy, in every look', () => {
  it('every class a row carries is one the CSS names', () => {
    for (const look of ACTIVITY_LOOKS)
      for (const { name, r, named } of ROWS) {
        const missing = all(rowOf(r, look, named)).flatMap((e) => e.cls.filter((c) => !NAMED.has(c)))
        expect(missing, `${look}: ${name}`).toEqual([])
      }
  })

  it('every class section 39 styles a row with turns up in a row of some look', () => {
    const seen = new Set(ACTIVITY_LOOKS.flatMap((look) => ROWS.flatMap(({ r, named }) => all(rowOf(r, look, named)).flatMap((e) => e.cls))))
    const rowClasses = [...SECTION_NAMED].filter((c) => /^activity-(row|art|amount|swap)/.test(c))
    expect(rowClasses.length).toBeGreaterThan(20)
    expect(rowClasses.filter((c) => !seen.has(c))).toEqual([])
    // the list's own classes are in the screen's markup
    const screen = readFileSync(new URL('../src/screens/activity.tsx', import.meta.url), 'utf8')
    expect([...SECTION_NAMED].filter((c) => /^activity__/.test(c) && !screen.includes(c))).toEqual([])
    // each look is a class on the list the section names, and nothing else is
    const looks = [...SECTION_NAMED].filter((c) => /^activity--/.test(c)).map((c) => c.slice('activity--'.length))
    expect(looks.every((l) => (ACTIVITY_LOOKS as readonly string[]).includes(l)), looks.join()).toBe(true)
    for (const look of ACTIVITY_LOOKS) expect(SECTION, look).toContain(`.activity--${look}`)
  })

  it('every <svg> in a row takes its width and height from a rule: its own class, or an ancestor’s with “svg”', () => {
    const sizeOf = (svg: El) => {
      const own = RULES.filter((r) => svg.cls.some((c) => r.sel === `.${c}`))
      const ancestors: string[] = []
      for (let p = svg.parent; p; p = p.parent) ancestors.push(...p.cls)
      const under = RULES.filter((r) => ancestors.some((c) => r.sel === `.${c} svg` || r.sel === `.${c} > svg`))
      const d = Object.assign({}, ...[...under, ...own].map((r) => r.decls)) as Record<string, string>
      return [d.width, d.height]
    }
    for (const look of ACTIVITY_LOOKS)
      for (const { name, r, named } of ROWS)
        for (const svg of all(rowOf(r, look, named)).filter((e) => e.tag === 'svg')) {
          const [w, h] = sizeOf(svg)
          expect([!!w, !!h], `${look}: ${name}: <svg class="${svg.cls.join(' ')}">`).toEqual([true, true])
        }
    // the swap's arrow and the kind's icon at the size of their words, never the browser's 300 × 150
    expect([rule('.activity-swap__arrow').width, rule('.activity-swap__arrow').height]).toEqual(['1em', '1em'])
    expect([rule('.activity-row__icon').width, rule('.activity-row__icon').height]).toEqual(['1em', '1em'])
  })

  it('the kind’s icon stands on the title’s line, just before its words, at their size, with a gap; the time apart from the title', () => {
    for (const look of ACTIVITY_LOOKS)
      for (const { name, r, named } of ROWS) {
        const row = rowOf(r, look, named)
        const title = find(row, 'activity-row__title')!
        const [first, ...rest] = title.kids
        if (look !== 'strip' && name === 'nothing moved and no party') {
          // the art holds the icon, the title none
          expect(typeof first, `${look}: ${name}`).toBe('string')
          continue
        }
        expect((first as El).cls, `${look}: ${name}`).toEqual(['activity-row__icon'])
        expect(rest.map(text).join(''), `${look}: ${name}`).toBe(r.title)
        // the time is never in the title's element
        expect(all(title).some((e) => e.tag === 'time'), `${look}: ${name}`).toBe(false)
      }
    const t = rule('.activity-row__title')
    // a glyph 4 px from its own words (design/README.md, "Spacing")
    expect([t.display, t['align-items'], t.gap]).toEqual(['inline-flex', 'center', 'var(--space-1)'])
    expect(rule('.activity-row__line').gap).toBe('var(--space-3)')
    expect(rule('.activity-row__line').display).toBe('flex')
  })

  it('the amount on the title’s line, at its far end (the headline’s first, alone, a size larger); a swap on one line, a small arrow between its two', () => {
    for (const look of ACTIVITY_LOOKS)
      for (const { name, r, named } of ROWS) {
        const row = rowOf(r, look, named)
        const lines = all(row).filter((e) => e.cls.includes('activity-row__line'))
        const swap = find(row, 'activity-swap')
        if (r.swap) {
          expect(swap, `${look}: ${name}`).toBeTruthy()
          expect(swap!.kids.filter((k) => typeof k !== 'string').map((k) => (k as El).cls[0]), `${look}: ${name}`).toEqual(['activity-amount', 'activity-swap__arrow', 'sr-only', 'activity-amount'])
          continue
        }
        const amount = find(row, 'activity-amount')
        if (!amount) continue
        const line = lines.find((l) => all(l).includes(amount))!
        expect(line, `${look}: ${name}`).toBeTruthy()
        if (look === 'headline') expect(line.cls, name).toContain('activity-row__line--lead')
        else expect(all(line).some((e) => e.cls.includes('activity-row__title')), `${look}: ${name}`).toBe(true)
      }
    const s = rule('.activity-swap')
    expect([s.display, s['white-space'], s['align-items']]).toEqual(['inline-flex', 'nowrap', 'center'])
    expect(rule('.activity-amount')['white-space']).toBe('nowrap')
  })

  it('every mark in the art one size, the large picture’s, 32 px: a coin, ETH’s disc, a letter disc and the party’s picture; a swap’s two smaller, one size, in the same square', () => {
    const art = rule('.activity-art')
    expect([art.width, art.height, art['--logo-size']]).toEqual(['var(--picture-lg)', 'var(--picture-lg)', 'var(--picture-lg)'])
    expect(rule('.activity')['--activity-art']).toBe('var(--picture-lg)')
    // the party's picture in the art at the art's size, whatever its own size class
    expect(rule('.activity-art--party > .addr-pic')['--addr-pic']).toBe('var(--picture-lg)')
    // a coin, ETH's disc and the letter disc are each --logo-size across (30)
    expect(rule('.token-row__mark').width).toBe('var(--logo-size)')
    expect(rule('.token-row__logo--disc').width).toBe('var(--logo-size)')
    expect(rule('.token-row__logo').width).toBe('calc(var(--logo-size) * 4 / 3)')
    const tok = rule('.activity-art--swap > .activity-art__token')
    expect([tok.width, tok.height, tok['--logo-size']]).toEqual(['var(--space-5)', 'var(--space-5)', 'var(--space-5)'])
    // the strip's logos the size of the party's picture on its rows, 24 px
    const logo = rule('.activity-amount__logo')
    expect([logo.width, logo.height, logo['--logo-size']]).toEqual(['var(--picture)', 'var(--picture)', 'var(--picture)'])
    for (const look of ACTIVITY_LOOKS)
      for (const { name, r, named } of ROWS) {
        const row = rowOf(r, look, named)
        const a = find(row, 'activity-art')
        if (look === 'strip') {
          expect(a, name).toBeUndefined()
          // its pictures 24 px, as its logos
          for (const p of all(row).filter((e) => e.cls.includes('addr-pic'))) expect(p.props['data-size'], name).toBe(24)
          continue
        }
        expect(a, `${look}: ${name}`).toBeTruthy()
        const pics = all(a!).filter((e) => e.cls.includes('addr-pic'))
        // a picture alone in the art is held to it, 32 px; the pair's on its token is 24
        if (a!.cls.includes('activity-art--party')) expect(pics.map((p) => p.props['data-size']), `${look}: ${name}`).toEqual([32])
        if (a!.cls.includes('activity-art--pair')) expect(pics.map((p) => p.cls.includes('activity-art__party')), `${look}: ${name}`).toEqual([true])
        // the people: the party's picture wherever there is a party and no swap
        if (look === 'people' && r.party && !r.swap) expect(a!.props['data-art'], name).toBe('party')
        // never a picture twice on a row
        expect(all(row).filter((e) => e.cls.includes('addr-pic')).length, `${look}: ${name}`).toBeLessThanOrEqual(1)
      }
  })
})

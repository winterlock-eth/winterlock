// Activity's rows against the design copy's rules (design/components.css, 39): the markup carries
// only classes the CSS names, every class section 39 styles a row with turns up in a row, every
// <svg> in a row has its size from a rule, the kind's icon stands on the title's line at its size,
// every mark in the art is one size, what moved stands at the end of the title's line, a swap's
// what left there and what came in under it, and every row kind has its time in one place, the
// second line's words. To sign's three boxes and its count badge, against the same rules. Nothing
// here lays anything out: the rows are called as functions and their trees walked, and the CSS is
// read as text, rule by rule.

import { readFileSync } from 'node:fs'
import { type Address, getAddress, keccak256, parseEther, parseUnits, toBytes } from 'viem'
import { describe, expect, it } from 'vitest'
import { type ActivityEntry, type PendingEntry, SIGN_LOOKS } from '../src/lib/activity'
import { PendingGroup, type RowModel, Row, pastRow, waitingRow } from '../src/screens/activity'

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

/** A row of every kind: in and out with their logos, a letter disc, a name, a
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
  { name: 'a swap past its room', r: pastRow(past({ kind: 'call', party: DAPP, swap: { out: weth('0.5'), in: usdc('1234.56') } })) },
  { name: 'what else moved', r: pastRow(past({ kind: 'call', amount: ETH('0.02'), moved: [{ ...usdc('5'), way: 'in' }, { ...frost('3'), way: 'out' }], party: DAPP })) },
  { name: 'nothing moved and no party', r: pastRow(past({ kind: 'other', change: 'settings' })) },
  { name: 'waiting to send', r: waitingRow({ ...waiting({ kind: 'sent', amount: ETH('0.25'), party: CAROL }), chain: CHAIN }, CAROL, CHAIN), named: true },
  { name: 'waiting, a call', r: waitingRow({ ...waiting({ kind: 'call', party: DAPP }), chain: CHAIN }, CAROL, CHAIN) },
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

const rowOf = (r: RowModel, named = false) => expand(Row({ r, chain: CHAIN, you: YOU, name: named ? { name: 'Carol', from: 'book' } : null }), null)[0] as El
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

describe('Activity’s rows against the design copy', () => {
  it('every class a row carries is one the CSS names', () => {
    for (const { name, r, named } of ROWS) {
      const missing = all(rowOf(r, named)).flatMap((e) => e.cls.filter((c) => !NAMED.has(c)))
      expect(missing, name).toEqual([])
    }
  })

  it('every class section 39 styles a row with turns up in a row; the list’s own in the screen’s markup; no look but the ledger', () => {
    const seen = new Set(ROWS.flatMap(({ r, named }) => all(rowOf(r, named)).flatMap((e) => e.cls)))
    const rowClasses = [...SECTION_NAMED].filter((c) => /^activity-(row|art|amount|swap)/.test(c))
    expect(rowClasses.length).toBeGreaterThan(20)
    expect(rowClasses.filter((c) => !seen.has(c))).toEqual([])
    const screen = readFileSync(new URL('../src/screens/activity.tsx', import.meta.url), 'utf8')
    expect([...SECTION_NAMED].filter((c) => /^activity__/.test(c) && !screen.includes(c))).toEqual([])
    // A is decided: no class of another look, nor its pieces, in the section or the screen
    for (const gone of ['activity--pair', 'activity--headline', 'activity--strip', 'activity--people', 'activity-art--pair', 'activity-art__party', 'activity-amount__logo', 'activity-row__line--lead']) {
      expect(SECTION_NAMED.has(gone), gone).toBe(false)
      expect(screen.includes(gone), gone).toBe(false)
    }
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
    for (const { name, r, named } of ROWS)
      for (const svg of all(rowOf(r, named)).filter((e) => e.tag === 'svg')) {
        const [w, h] = sizeOf(svg)
        expect([!!w, !!h], `${name}: <svg class="${svg.cls.join(' ')}">`).toEqual([true, true])
      }
    // the swap's arrow and the kind's icon at the size of their words, never the browser's 300 × 150
    expect([rule('.activity-swap__arrow').width, rule('.activity-swap__arrow').height]).toEqual(['1em', '1em'])
    expect([rule('.activity-row__icon').width, rule('.activity-row__icon').height]).toEqual(['1em', '1em'])
  })

  it('the kind’s icon stands on the title’s line, just before its words, at their size, with a gap; the time apart from the title', () => {
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const title = find(row, 'activity-row__title')!
      const [first, ...rest] = title.kids
      if (name === 'nothing moved and no party') {
        // the art holds the icon, the title none
        expect(typeof first, name).toBe('string')
        continue
      }
      expect((first as El).cls, name).toEqual(['activity-row__icon'])
      expect(rest.map(text).join(''), name).toBe(r.title)
      // the time is never in the title's element
      expect(all(title).some((e) => e.tag === 'time'), name).toBe(false)
    }
    const t = rule('.activity-row__title')
    // a glyph 4 px from its own words (design/README.md, "Spacing")
    expect([t.display, t['align-items'], t.gap]).toEqual(['inline-flex', 'center', 'var(--space-1)'])
    expect(rule('.activity-row__line').gap).toBe('var(--space-3)')
    expect(rule('.activity-row__line').display).toBe('flex')
  })

  it('what moved at the end of the title’s line: the amount, or a swap’s what left, with the arrow and what came in at the end of the second line', () => {
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const main = find(row, 'activity-row__main')!
      const [first, second] = main.kids as El[]
      expect(first.cls, name).toEqual(['activity-row__line'])
      // the network's name after the title, for a screen reader (out of the line's flow: .sr-only)
      expect((first.kids[1] as El).cls, name).toEqual(['sr-only'])
      if (r.swap) {
        // the title, then what left, alone; under it when, then the arrow and what came in
        expect(first.kids.map((k) => (k as El).cls[0]), name).toEqual(['activity-row__title', 'sr-only', 'activity-swap'])
        const out = first.kids[2] as El
        expect(out.props['data-part'], name).toBe('out')
        expect(out.kids.filter((k) => typeof k !== 'string').map((k) => (k as El).cls[0]), name).toEqual(['activity-amount', 'sr-only'])
        expect(second.cls, name).toEqual(['activity-row__line'])
        const got = second.kids[1] as El
        expect([got.props['data-part'], got.props['aria-hidden']], name).toEqual(['in', 'true'])
        expect(got.kids.map((k) => (k as El).cls[0]), name).toEqual(['activity-swap__arrow', 'activity-amount'])
        // no sign on either: the arrow says the way
        expect(all(row).filter((e) => e.cls.includes('activity-amount__figure')).map((e) => text(e)[0]), name).not.toContain('+')
        continue
      }
      const amount = find(row, 'activity-amount')
      if (!amount) continue
      // the first amount on the title's line, its last piece; what else moved under, at the row's end
      expect(first.kids[first.kids.length - 1], name).toBe(amount)
      expect(all(first).some((e) => e.cls.includes('activity-row__title')), name).toBe(true)
    }
    const s = rule('.activity-swap')
    expect([s.display, s['white-space'], s['align-items']]).toEqual(['inline-flex', 'nowrap', 'center'])
    expect(rule('.activity-amount')['white-space']).toBe('nowrap')
    // a line's two ends: its words, then what moved
    expect(rule('.activity-row__line')['justify-content']).toBe('space-between')
    expect(rule('.activity-row__more')['align-items']).toBe('flex-end')
  })

  it('every row kind has its time in one place: the second line’s words, after the party where there is one, never on the title’s line', () => {
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const main = find(row, 'activity-row__main')!
      const [first, second] = main.kids as El[]
      const isWhen = (e: El) => e.tag === 'time' || e.props['data-testid'] === 'activity-signed'
      // never on the title's line
      expect(all(first).some(isWhen), name).toBe(false)
      // on the second line, in its words: the line itself, or its first part where an amount shares it (a swap)
      const words = second.cls.includes('activity-row__flow') ? second : (second.kids[0] as El)
      expect([words.cls, all(words).filter(isWhen).length], name).toEqual([['activity-row__flow', 'activity-row__meta'], 1])
      // only once on the row
      expect(all(row).filter(isWhen).length, name).toBe(1)
      // after the party, where there is one: its last words
      const party = find(words, 'activity-row__party')
      if (party) expect(all(party).some(isWhen), name).toBe(true)
      else expect(words.kids.filter((k) => typeof k !== 'string').length, name).toBe(1)
    }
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
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const a = find(row, 'activity-art')
      expect(a, name).toBeTruthy()
      const pics = all(a!).filter((e) => e.cls.includes('addr-pic'))
      // a picture alone in the art is held to it, 32 px
      if (a!.cls.includes('activity-art--party')) expect(pics.map((p) => p.props['data-size']), name).toEqual([32])
      // the party's picture in the art where nothing moved, else beside its words
      expect(a!.props['data-art'], name).toBe(r.swap ? 'swap' : r.amounts.length ? 'token' : r.party ? 'party' : 'none')
      // never a picture twice on a row
      expect(all(row).filter((e) => e.cls.includes('addr-pic')).length, name).toBeLessThanOrEqual(1)
    }
  })
})

describe('To sign’s box and its count badge, against the design copy', () => {
  const group = (box: (typeof SIGN_LOOKS)[number], id: 'to-sign' | 'waiting' = 'to-sign') => expand(PendingGroup({ id, n: 2, box, children: [] }), null)[0] as El

  it('To sign: its box’s class, and the count badge after its heading’s words; Waiting: neither', () => {
    for (const box of SIGN_LOOKS) {
      const g = group(box)
      expect(g.cls, box).toEqual(['activity__group', 'activity__group--to-sign', `activity__group--${box}`])
      expect(g.props['data-box'], box).toBe(box)
      const h = find(g, 'activity__heading')!
      expect(h.kids[0], box).toBe('To sign')
      const badge = find(h, 'count-badge')!
      expect([text(badge), badge.props['aria-hidden'], badge.props['data-testid']], box).toEqual(['2', 'true', 'wait-mark'])
      // the words a screen reader hears after the heading's
      expect(text(find(h, 'sr-only')!), box).toBe(', 2 to sign')
    }
    const w = group('tint', 'waiting')
    expect(w.cls).toEqual(['activity__group'])
    expect(find(w, 'count-badge')).toBeUndefined()
    expect(text(find(w, 'activity__heading')!)).toBe('Waiting')
  })

  it('the badge 8 px after the heading’s words, on its line; the box edge to edge, its rows at their own place, amber only from the tokens', () => {
    const h = rule('.activity__heading')
    expect([h.display, h['align-items'], h.gap]).toEqual(['flex', 'center', 'var(--space-2)'])
    // edge to edge: the screen's side given back, and the same side inside, so the rows keep their place
    // under 28rem the screen's side, from it the wide one, as the body's (the @container rule after)
    expect(RULES.filter((r) => r.sel === '.activity').map((r) => r.decls['--activity-side'])).toEqual(['var(--screen-side)', 'var(--screen-side-wide)'])
    const box = rule('.activity__group--to-sign')
    expect([box['margin-inline'], box['padding-inline']]).toEqual(['calc(-1 * var(--activity-side))', 'var(--activity-side)'])
    expect(box['padding-block']).toMatch(/^var\(--space-\d\)$/)
    // its rows untouched: no rule of the box reaches into them
    expect(RULES.filter((r) => r.sel.startsWith('.activity__group--') && r.sel.includes('activity-row'))).toEqual([])
    // the three: a tint, an amber line on its left, a hairline round it; none moves the rows
    expect(rule('.activity__group--tint').background).toBe('var(--tint-amber)')
    expect(rule('.activity__group--bar')['box-shadow']).toBe('inset var(--rule-w-strong) 0 0 var(--state-amber)')
    expect(rule('.activity__group--outline')['box-shadow']).toBe('inset 0 0 0 var(--rule-w) var(--state-amber)')
    for (const b of SIGN_LOOKS) expect(Object.keys(rule(`.activity__group--${b}`)).filter((k) => /margin|padding|border|width/.test(k)), b).toEqual([])
    // the tint is the badge's amber, the toolbar's (section 51), thinned
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    expect(tokens).toMatch(/\n\s*--tint-amber: color-mix\(in srgb, var\(--state-amber\) \d+%, transparent\);/)
    expect(rule('.count-badge').background).toBe('var(--state-amber)')
  })
})

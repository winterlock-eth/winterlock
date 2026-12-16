// Activity's rows against the design copy's rules (design/components.css, 39): the markup carries
// only classes the CSS names, every class section 39 styles a row with turns up in a row, every
// <svg> in a row has its size from a rule, every mark in the art is one size; the row's grid: every
// kind of row fills the same six slots in the same order (the kind's icon, the title, the amount;
// the party's picture, the party, the time), each holding what the section's table says, never a
// third line; the rows 4 px apart; the second look, the dollar value at the second line's end; a swap's two tokens from
// bottom left to top right, clear of the network's logo. To sign's tint and its count badge, and the
// filter at the end of the first heading's line with its dot, in a day's heading's colour; the
// network's logo clear of the # badge on a party's picture; all against the same rules.
// Nothing here lays anything out: the rows are called as functions and their trees walked, and the
// CSS is read as text, rule by rule; the layout itself was measured in Chrome at 320 and 360 px.

import { readFileSync } from 'node:fs'
import { type Address, getAddress, keccak256, parseEther, parseUnits, toBytes } from 'viem'
import { describe, expect, it } from 'vitest'
import { type ActivityEntry, NO_FILTER, type PendingEntry, filtering, withToken } from '../src/lib/activity'
import { FilterView, Head, PendingGroup, type RowModel, Row, pastRow, waitingRow } from '../src/screens/activity'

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
 * party alone, your own signer, a call that moved ETH, a failed call, a swap of two coins and one
 * from ETH's disc, what else moved, a long amount, a row with nothing moved and no party, and what
 * waits. */
const ROWS: { name: string; r: RowModel; named?: boolean }[] = [
  { name: 'received from a name', r: pastRow(past({ kind: 'received', amount: usdc('1234.56'), party: CAROL })), named: true },
  { name: 'sent, a short address', r: pastRow(past({ kind: 'sent', amount: ETH('0.08'), party: CAROL })) },
  { name: 'a call that moved ETH', r: pastRow(past({ kind: 'call', amount: ETH('0.03'), party: DAPP })) },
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
/** What the eye reads: the text but a screen reader's own words. */
const seen = (el: El | string): string => (typeof el === 'string' ? el : el.cls.includes('sr-only') ? '' : el.kids.map(seen).join(''))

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
    // A is decided: no class of another look, nor its pieces, in the section or the screen; nor
    // the pieces the grid replaced: the swap's arrow under what left, the lines' flow, what else
    // moved one to a line
    for (const gone of ['activity--pair', 'activity--headline', 'activity--strip', 'activity--people', 'activity-art--pair', 'activity-art__party', 'activity-amount__logo', 'activity-row__line--lead', 'activity-swap__arrow', 'activity-swap--step', 'activity-row__flow', 'activity-row__more']) {
      expect(SECTION_NAMED.has(gone), gone).toBe(false)
      expect(screen.includes(gone), gone).toBe(false)
    }
    expect(SECTION_NAMED.has('activity-swap')).toBe(false)
  })

  it('the rows 4 px apart in every list of them, To sign’s, Waiting’s and each day’s (Q130): a gap from the space tokens, the row’s own box as it was', () => {
    const rows = rule('.activity__rows')
    expect([rows.display, rows['flex-direction'], rows.gap]).toEqual(['flex', 'column', 'var(--space-1)'])
    const row = rule('.activity-row')
    expect([row.padding, row['min-height'], row.margin]).toEqual(['var(--space-2)', 'var(--target)', undefined])
    // the section says the new pitch: 62.4 px a row, 4 between, a row every 66.4 px
    expect(SECTION).toContain('66.4 px')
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
    // the kind's icon at the size of the title's words, never the browser's 300 × 150
    expect([rule('.activity-row__icon').width, rule('.activity-row__icon').height]).toEqual(['1em', '1em'])
    expect(rule('.activity-row__kind')['font-size']).toBe(rule('.activity-row__title')['font-size'])
  })

  it('every kind of row fills the same six slots, in the same order: the kind’s icon, the title and the amount on the first line; the party’s picture, the party and the time on the second', () => {
    const SLOTS = ['kind', 'title', 'amount', 'pic', 'party', 'end']
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const main = find(row, 'activity-row__main')!
      // every slot on every row, once, in reading order, empty where the row has nothing for it
      expect(all(main).flatMap((e) => (e.props['data-slot'] ? [e.props['data-slot']] : [])), name).toEqual(SLOTS)
      // the grid's four children: the kind's icon, the first line, the party's picture, the second line
      const kids = main.kids as El[]
      expect(kids.map((k) => k.cls.join(' ')), name).toEqual(['activity-row__kind', 'activity-row__line', 'activity-row__pic', 'activity-row__line activity-row__meta'])
      // each line its words' slot first and its figure's last; the network's name for a screen reader
      // between, on every row but a signer or threshold change (Q130)
      expect(kids[1].kids.map((k) => (k as El).cls[0]), name).toEqual(r.kind === 'signers' ? ['activity-row__title', 'activity-row__amount'] : ['activity-row__title', 'sr-only', 'activity-row__amount'])
      expect(kids[3].kids.map((k) => (k as El).cls[0]), name).toEqual(['activity-row__party', 'activity-row__end'])
      // never a third line: nothing else in the words
      expect(kids.length, name).toBe(4)
    }
  })

  it('what each kind puts in each slot, as the section’s table says', () => {
    const slots = (r: RowModel, named = false) => {
      const main = find(rowOf(r, named), 'activity-row__main')!
      const at = (s: string) => all(main).find((e) => e.props['data-slot'] === s)!
      const icon = all(at('kind')).find((e) => e.tag === 'svg')
      return {
        kind: icon ? String((icon.kids[0] as El).props.href).split('#')[1] : '',
        title: text(at('title')),
        amount: seen(at('amount')).replace(/\u00a0/g, ' '),
        pic: all(at('pic')).some((e) => e.cls.includes('addr-pic')),
        party: at('party'),
        end: at('end'),
      }
    }
    const eye = (el: El) =>
      all(el)
        .filter((e) => e.tag === 'time' || e.props['data-testid'] === 'activity-signed' || e.props['data-testid'] === 'activity-name' || e.cls.includes('addr-short'))
        .map((e) => e.tag)
    const byName = Object.fromEntries(ROWS.map((x) => [x.name, x]))
    const of = (n: string) => slots(byName[n].r, byName[n].named)
    // received: the token's logo, the receive icon, "Received", the amount in, the party's picture, its name alone, the time
    const received = of('received from a name')
    expect([received.kind, received.title, received.amount.startsWith('+'), received.pic]).toEqual(['action-receive', 'Received', true, true])
    expect(eye(received.party)).toEqual(['span'])
    expect(all(received.party).some((e) => e.cls.includes('addr-short'))).toBe(false)
    expect(eye(received.end)).toEqual(['time'])
    // sent: the amount out, a short address alone where nothing names the party
    const sent = of('sent, a short address')
    expect([sent.kind, sent.title, sent.amount.startsWith('−'), sent.pic]).toEqual(['action-send', 'Sent', true, true])
    expect(eye(sent.party)).toEqual(['code'])
    expect(eye(sent.end)).toEqual(['time'])
    // a swap: what left after its minus where the amount stands; "for" and what came in where the party stands, no picture
    const swap = of('a swap of two coins')
    expect([swap.kind, swap.title, swap.amount, swap.pic]).toEqual(['activity-swap', 'Swapped', '−41.86 USDC', false])
    const forIn = all(swap.party).find((e) => e.props['data-testid'] === 'activity-for')!
    expect(seen(forIn).replace(/\u00a0/g, ' ')).toBe('for 0.0278 WETH')
    expect(eye(swap.end)).toEqual(['time'])
    // a contract call: its amount, the party's picture and short address
    const call = of('a call that moved ETH')
    expect([call.kind, call.title, call.amount, call.pic]).toEqual(['activity-call', 'Contract call', '−0.03 ETH', true])
    expect(eye(call.party)).toEqual(['code'])
    // a call that moved nothing: no amount, the party's picture in the art, its line's picture slot empty
    const none = of('a call that moved nothing')
    expect([none.kind, none.amount, none.pic]).toEqual(['activity-call', '', false])
    expect(eye(none.party)).toEqual(['code'])
    // a failed call: "Failed" where the amount stands
    const failed = of('a failed call')
    expect([failed.title, failed.amount, failed.pic]).toEqual(['Contract call', 'Failed', true])
    // a signer change: no amount, the signer's picture in the art, its short address on the second line
    const signer = of('your signer added')
    expect([signer.kind, signer.title, signer.amount, signer.pic]).toEqual(['activity-signers', 'Signer added', '', false])
    expect(eye(signer.party)).toEqual(['code'])
    expect(eye(signer.end)).toEqual(['time'])
    // what waits: its signatures where the time stands, "1 of 2", whole for a screen reader
    const waits = of('waiting to send')
    expect([waits.title, waits.amount, waits.pic]).toEqual(['Send', '−0.25 ETH', true])
    const signed = all(waits.end).find((e) => e.props['data-testid'] === 'activity-signed')!
    expect([signed.props.title, text(signed.kids[0] as El), text(signed.kids[1] as El)]).toEqual(['1 of 2 signed', '1 of 2', '1 of 2 signed'])
    // what else moved: the first amount, then how many more
    const more = of('what else moved')
    expect(more.amount).toBe('−0.02 ETH+2')
    const count = all(find(rowOf(byName['what else moved'].r), 'activity-row__amount')!).find((e) => e.props['data-testid'] === 'activity-count')!
    expect([count.props.title, text(count)]).toEqual(['+5 USDC, −3 FROST', '+2, received 5 USDC, sent 3 FROST'])
    // a row with nothing moved and no party: the art holds the kind's icon, the kind's slot is empty
    const bare = of('nothing moved and no party')
    expect([bare.kind, bare.title, bare.amount, bare.pic, seen(bare.party)]).toEqual(['', 'Settings changed', '', false, ''])
    // the time, or the signatures, only ever in the end slot, once a row
    for (const { name, r, named } of ROWS) {
      const row = rowOf(r, named)
      const isWhen = (e: El) => e.tag === 'time' || e.props['data-testid'] === 'activity-signed'
      expect(all(row).filter(isWhen).length, name).toBe(1)
      expect(all(slots(r, named).end).filter(isWhen).length, name).toBe(1)
    }
  })

  it('the grid in the design copy: a 24 px first column 8 px before the words, the second line the picture’s height, each line’s words at its start and its figure at its end, the words cut before they wrap', () => {
    const main = rule('.activity-row__main')
    expect([main.display, main['grid-template-columns'], main['grid-template-rows'], main['column-gap'], main['align-items']]).toEqual(['grid', 'var(--picture) minmax(0, 1fr)', 'auto minmax(var(--picture), auto)', 'var(--space-2)', 'center'])
    // the kind's icon over the party's picture, both centred in the first column
    expect([rule('.activity-row__kind')['grid-row'], rule('.activity-row__pic')['grid-row']]).toEqual(['1', '2'])
    const first = RULES.find((r) => r.sel === '.activity-row__kind' && r.decls['grid-column'])!.decls
    expect([first['grid-column'], first['place-items']]).toEqual(['1', 'center'])
    // the party's picture the column's width, 24 px
    expect(rule('.addr-pic')['--addr-pic']).toBe('var(--picture)')
    const line = rule('.activity-row__line')
    expect([line.display, line['grid-column'], line['justify-content'], line.gap]).toEqual(['flex', '2', 'space-between', 'var(--space-3)'])
    // the words cut with "…" before they wrap, the time never
    expect([rule('.activity-row__party')['min-width'], rule('.activity-row__party')['white-space']]).toEqual(['0', 'nowrap'])
    const who = rule('.activity-row__who')
    expect([who['min-width'], who.overflow, who['text-overflow']]).toEqual(['0', 'hidden', 'ellipsis'])
    expect([rule('.activity-row__end').flex, rule('.activity-row__end')['white-space']]).toEqual(['none', 'nowrap'])
    expect(rule('.activity-row__party > :not(.activity-row__who)').flex).toBe('none')
    expect(rule('.activity-row__title').flex).toBe('none')
    // the count of what else moved 4 px after the amount, muted
    expect(rule('.activity-row__amount').gap).toBe('var(--space-1)')
    expect(rule('.activity-row__count').color).toBe('var(--text-muted)')
    // one colour rule: in the text colour, out muted; a swap's what came in at the second line's size
    expect(rule('.activity-amount').color).toBe('var(--text-main)')
    expect(rule('.activity-amount--out').color).toBe('var(--text-muted)')
    expect(rule('.activity-row__who > .activity-amount').display).toBe('inline')
  })

  it('the second look, the dollar value at the second line’s end: the value there where the token has a price, the time after the party and a dot; empty where it has none', () => {
    const valued = (r: RowModel, usd: number | null, named = false) => find(expand(Row({ r, chain: CHAIN, you: YOU, name: named ? { name: 'Carol', from: 'book' } : null, end: 'value', usd }), null)[0] as El, 'activity-row__main')!
    const at = (main: El, s: string) => all(main).find((e) => e.props['data-slot'] === s)!
    const received = ROWS[0]
    const main = valued(received.r, 1234.44, true)
    expect(text(at(main, 'end'))).toBe('$1,234.44')
    expect(all(at(main, 'end')).find((e) => e.props['data-testid'] === 'activity-value')!.props['data-usd']).toBe('1234.44')
    const party = at(main, 'party')
    expect(party.kids.map((k) => (typeof k === 'string' ? k : (k as El).tag))).toEqual(['span', 'span', 'time'])
    expect(text(party.kids[1] as El)).toBe('·')
    // no price: the end empty, the time still after the party
    const call = valued(ROWS.find((x) => x.name === 'a call that moved nothing')!.r, null)
    expect(text(at(call, 'end'))).toBe('')
    expect(all(at(call, 'party')).some((e) => e.tag === 'time')).toBe(true)
    // the same six slots
    expect(all(main).flatMap((e) => (e.props['data-slot'] ? [e.props['data-slot']] : []))).toEqual(['kind', 'title', 'amount', 'pic', 'party', 'end'])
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
    // from bottom left to top right: what left at the bottom left, what came in at the top right and
    // in front, so the network's logo on the bottom-right corner covers neither
    const out = rule('.activity-art__token--out')
    const got = rule('.activity-art__token--in')
    expect([out.bottom, out.left, out.top, out.right]).toEqual(['0', '0', undefined, undefined])
    expect([got.top, got.right, got.bottom, got.left, got['z-index']]).toEqual(['0', '0', undefined, undefined, '1'])
    // each trades places along that diagonal: right and up, left and down
    const frames = (name: string) => CSS.slice(CSS.indexOf(`@keyframes ${name} {`), CSS.indexOf('}\n}', CSS.indexOf(`@keyframes ${name} {`)))
    expect(frames('activity-swap-out')).toContain('translate(calc(var(--picture-lg) - var(--space-5)), calc(var(--space-5) - var(--picture-lg)))')
    expect(frames('activity-swap-in')).toContain('translate(calc(var(--space-5) - var(--picture-lg)), calc(var(--picture-lg) - var(--space-5)))')
    // the logo's centre on the coin's rim at 45° bottom right, 16 px: its edge meets the top-right
    // coin's (20 px at the top right of 32), never inside it
    const net = rule('.activity-art__net')
    expect([net['inset-inline-end'], net['inset-block-end']]).toEqual(['calc(var(--picture-lg) * 0.1464 - var(--net-mark) / 2)', 'calc(var(--picture-lg) * 0.1464 - var(--net-mark) / 2)'])
    const centre = 32 - 32 * 0.1464
    expect(Math.hypot(centre - (32 - 10), centre - 10)).toBeGreaterThanOrEqual(10 + 8)
    expect(Math.hypot(centre - 10, centre - (32 - 10))).toBeGreaterThanOrEqual(10 + 8)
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

  it('on a party’s picture with the # badge, the network’s logo on the art’s top-right corner, clear of the badge on the bottom-right; on any other art, the bottom-right', () => {
    const artOf = (name: string) => find(rowOf(ROWS.find((x) => x.name === name)!.r), 'activity-art')!
    // your signer added: the picture alone, no network's logo, as on every signer or threshold
    // change (Q130)
    const signer = artOf('your signer added')
    expect(signer.cls).toEqual(['activity-art', 'activity-art--party'])
    const pic = signer.kids[0] as El
    expect(pic.cls).toContain('addr-pic')
    expect(all(pic).some((e) => e.cls.includes('addr-pic__cue'))).toBe(false)
    expect(signer.kids.length).toBe(1)
    // a call that moved nothing: the party's picture, the network's logo beside it in the art;
    // Activity's pictures carry no # badge here, so its logo stays on the bottom-right
    const call = artOf('a call that moved nothing')
    expect(all(call).some((e) => e.cls.includes('addr-pic__cue'))).toBe(false)
    expect((call.kids[1] as El).cls).toContain('activity-art__net')
    // the rule: the top-right corner, its centre on the same rim at 45°
    const top = rule('.activity-art--party:has(.addr-pic__cue) > .activity-art__net')
    expect([top['inset-block-start'], top['inset-block-end']]).toEqual(['calc(var(--picture-lg) * 0.1464 - var(--net-mark) / 2)', 'auto'])
    expect(top['inset-inline-end']).toBeUndefined()
    // the logo, 16 px ringed 1.5 px, and the badge, a 12 px disc centred on the picture's
    // bottom-right corner, apart; on the bottom-right they overlapped
    const rim = 32 * 0.1464
    const badge = { x: 32, y: 32, r: 6 }
    const reach = 8 + 1.5
    expect(Math.hypot(32 - rim - badge.x, rim - badge.y)).toBeGreaterThan(reach + badge.r)
    expect(Math.hypot(32 - rim - badge.x, 32 - rim - badge.y)).toBeLessThan(reach + badge.r)
  })
})

describe('To sign’s box and its count badge, against the design copy', () => {
  const group = (id: 'to-sign' | 'waiting' = 'to-sign') => expand(PendingGroup({ id, n: 2, children: [] }), null)[0] as El

  it('To sign: its box’s class, and the count badge after its heading’s words; Waiting: neither', () => {
    const g = group()
    expect(g.cls).toEqual(['activity__group', 'activity__group--to-sign'])
    expect(g.props['data-box']).toBeUndefined()
    const h = find(g, 'activity__heading')!
    expect(h.kids[0]).toBe('To sign')
    const badge = find(h, 'count-badge')!
    expect([text(badge), badge.props['aria-hidden'], badge.props['data-testid']]).toEqual(['2', 'true', 'wait-mark'])
    // the words a screen reader hears after the heading's
    expect(text(find(h, 'sr-only')!)).toBe(', 2 to sign')
    const w = group('waiting')
    expect(w.cls).toEqual(['activity__group'])
    expect(find(w, 'count-badge')).toBeUndefined()
    expect(text(find(w, 'activity__heading')!)).toBe('Waiting')
  })

  it('the badge 8 px after the heading’s words, on its line; the box edge to edge, a tint, its rows at their own place, amber only from the tokens', () => {
    const h = rule('.activity__heading')
    expect([h.display, h['align-items'], h.gap]).toEqual(['flex', 'center', 'var(--space-2)'])
    // edge to edge: the screen's side given back, and the same side inside, so the rows keep their place
    // under 28rem the screen's side, from it the wide one, as the body's (the @container rule after)
    expect(RULES.filter((r) => r.sel === '.activity').map((r) => r.decls['--activity-side'])).toEqual(['var(--screen-side)', 'var(--screen-side-wide)'])
    const box = rule('.activity__group--to-sign')
    expect([box['margin-inline'], box['padding-inline']]).toEqual(['calc(-1 * var(--activity-side))', 'var(--activity-side)'])
    expect(box['padding-block']).toMatch(/^var\(--space-\d\)$/)
    // the tint, the one box (Max, 15 Dec: "I like 1 with the box and the tint"); the line on its
    // left and the hairline round it are gone
    expect(box.background).toBe('var(--tint-amber)')
    expect(box['box-shadow']).toBeUndefined()
    for (const gone of ['activity__group--tint', 'activity__group--bar', 'activity__group--outline']) expect(NAMED.has(gone), gone).toBe(false)
    // its rows untouched: no rule of the box reaches into them
    expect(RULES.filter((r) => r.sel.startsWith('.activity__group--') && r.sel.includes('activity-row'))).toEqual([])
    // the tint is the badge's amber, the toolbar's (section 51), thinned
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    expect(tokens).toMatch(/\n\s*--tint-amber: color-mix\(in srgb, var\(--state-amber\) \d+%, transparent\);/)
    expect(rule('.count-badge').background).toBe('var(--state-amber)')
  })
})

describe('the filter on the first heading’s line, against the design copy', () => {
  const NETS = [1, 42161, 8453]
  const ARB_USDC = getAddress('0xaf88d065e77c8cc2239327c5edb3a432268e5831')
  const TOKENS = [
    { chain: 1, token: null, symbol: 'ETH' },
    { chain: 42161, token: ARB_USDC, symbol: 'USDC' },
  ]
  const filterOf = (filter = NO_FILTER, open = false) => FilterView({ nets: NETS, tokens: TOKENS, filter, set: () => {}, open })
  const view = (...a: Parameters<typeof filterOf>) => expand(filterOf(...a), null)[0] as El
  const button = (el: El) => all(el).find((e) => e.props['data-testid'] === 'activity-filter-button')!

  it('a heading’s line holds the heading and, at its end, the filter; a heading alone stands as it was', () => {
    const line = expand(Head({ filter: filterOf(), children: 'Today' }), null)[0] as El
    expect([line.tag, line.cls]).toEqual(['div', ['activity__head']])
    expect(line.kids[0]).toBe('Today')
    expect((line.kids[1] as El).cls).toEqual(['menu-anchor', 'activity__filter'])
    expect(expand(Head({ children: 'Today' }), null)).toEqual(['Today'])
    // To sign's heading on its line with the filter, the badge still after its words
    const g = expand(PendingGroup({ id: 'to-sign', n: 1, filter: filterOf(), children: [] }), null)[0] as El
    const head = find(g, 'activity__head')!
    expect(head.kids.map((k) => (k as El).cls[0])).toEqual(['activity__heading', 'menu-anchor'])
    expect(find(head, 'count-badge')).toBeDefined()
    // the line: a flex row, 12 px at least between the heading and the filter, the filter at its end
    const r = rule('.activity__head')
    expect([r.display, r['align-items'], r.gap]).toEqual(['flex', 'center', 'var(--space-3)'])
    const f = rule('.activity__filter')
    expect([f['margin-inline-start'], f['margin-inline-end']]).toEqual(['auto', 'var(--space-1)'])
  })

  it('a quiet icon button, the funnel at 16 px in a 24 px box drawn into the heading’s 20 px line, in a day’s heading’s colour, its target a target tall', () => {
    const b = button(view())
    expect(b.cls).toEqual(['activity-filter'])
    expect([b.props['aria-haspopup'], b.props['aria-label'], b.props.title]).toEqual(['menu', 'Filter: every network and token', 'Filter: every network and token'])
    // no words: its name says what the list shows
    expect(text(b)).toBe('')
    const icon = all(b).find((e) => e.tag === 'svg')!
    expect(icon.cls).toEqual(['activity-filter__icon'])
    expect(String((icon.kids[0] as El).props.href)).toMatch(/#activity-filter$/)
    const r = rule('.activity-filter')
    expect([r.width, r.height, r['margin-block'], r.padding, r.border, r.color]).toEqual(['var(--space-6)', 'var(--space-6)', 'calc((var(--space-5) - var(--space-6)) / 2)', '0', '0', 'var(--text-muted)'])
    // "Today"'s colour, from the same token
    expect(r.color).toBe(rule('.activity__date').color)
    expect([rule('.activity-filter__icon').width, rule('.activity-filter__icon').height]).toEqual(['var(--space-4)', 'var(--space-4)'])
    expect(rule('.activity-filter::before').height).toBe('max(100%, var(--target))')
    // the sprite holds the funnel
    const sprite = readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')
    expect(sprite).toContain('<symbol id="activity-filter" viewBox="0 0 24 24">')
  })

  it('filtered, a dot on it in the funnel’s colour; never a line naming the filter; no other colour filtered, hovered or open; the inverted and count marks gone', () => {
    const b = button(view(withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })))
    expect(b.cls).toEqual(['activity-filter', 'activity-filter--dot'])
    expect([b.props['data-filtered'], b.props['aria-label']]).toEqual(['true', 'Filter: Arbitrum One, USDC'])
    expect(NAMED.has('activity-filter--dot')).toBe(true)
    // no words for the eye: a screen reader hears the button's name
    expect(text(b)).toBe('')
    // unfiltered, no dot
    expect(button(view(NO_FILTER)).cls).toEqual(['activity-filter'])
    // the dot: 8 px of the icon's colour ringed in the ground
    const dot = rule('.activity-filter--dot::after')
    expect([dot.width, dot.height, dot.border, dot.background]).toEqual(['var(--space-2)', 'var(--space-2)', 'var(--rule-w) solid var(--surface)', 'currentColor'])
    // the button's own rule alone sets its colour: none filtered, hovered or open; hovered or open,
    // the hover tint under it
    const coloured = RULES.filter((x) => /^\.activity-filter(--dot)?(?![\w-])/.test(x.sel) && x.decls.color).map((x) => x.sel)
    expect(coloured).toEqual(['.activity-filter'])
    expect(CSS).toContain('.activity-filter:is(:hover, :active, [aria-expanded="true"], .is-hover, .is-pressed) {\n  background: var(--tint-hover);\n}')
    for (const gone of ['activity-filter--invert', 'activity-filter--count', 'activity-filter__count']) expect(NAMED.has(gone), gone).toBe(false)
  })

  it('every class the filter carries, shut and open, is one the CSS names; the chip’s words, chevron and the Clear beside it are gone', () => {
    for (const f of [NO_FILTER, withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })])
      for (const open of [false, true]) {
        const missing = all(view(f, open)).flatMap((e) => e.cls.filter((c) => !NAMED.has(c)))
        expect(missing, `${filtering(f)} ${open}`).toEqual([])
      }
    for (const gone of ['activity-filter__what', 'activity-filter__part', 'activity-filter__chevron', 'menu--start']) expect(NAMED.has(gone), gone).toBe(false)
  })
})

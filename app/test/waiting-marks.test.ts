// What waits, from Max's note of 15 Dec (design/components.css, 51): the mark that something waits
// for this browser's signer (screens/switcher.tsx, WaitMark) in its three looks, where it counts
// (lib/account-menu.ts: an account's row, the toggle's other accounts, "Show all"), the two open
// choices as this browser's settings (lib/waiting-looks.ts), and Home's token list cut short while
// the block stands at its foot (screens/safe-shared.tsx, TokenList's cut). Nothing here renders
// preact: the components are called as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { TEXTS, menuParts, waitsAmong, waitsIn } from '../src/lib/account-menu'
import type { JoinedSafe } from '../src/lib/admin-join'
import { putSetting } from '../src/lib/db'
import type { Held } from '../src/lib/held-tokens'
import { soloSafe } from '../src/lib/solo'
import { waitingKey } from '../src/lib/waiting-badge'
import { FIRST_WAITING_LOOKS, FOOT_TOKENS, MARK_LOOK_KEY, WAITING_PLACE_KEY, waitingLooks } from '../src/lib/waiting-looks'
import { TEXTS as SHARED, TokenList } from '../src/screens/safe-shared'
import { WaitMark, Who } from '../src/screens/switcher'
import { freshDb, randAddress } from './helpers'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useId: () => 'tip-id',
}))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const expand = (n: unknown): unknown => {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)

const SEPOLIA = 11155111
const owner = randAddress()

describe('the mark', () => {
  it('a count, the toolbar’s in small: the number, aria-hidden, its words for a screen reader and in its title; 99+ past 99', () => {
    const tree = expand(WaitMark({ n: 2, look: 'count' }))
    const [mark] = find(tree, byTestid('wait-mark'))
    expect(mark.props.class).toBe('wait-mark wait-mark--count')
    expect(mark.props['aria-hidden']).toBe('true')
    expect(mark.props.title).toBe('2 to sign')
    expect(text(mark)).toBe('2')
    expect(text(find(tree, classed('sr-only'))[0])).toBe(', 2 to sign')
    expect(text(find(expand(WaitMark({ n: 120, look: 'count' })), byTestid('wait-mark'))[0])).toBe('99+')
  })

  it('a dot: no number, its words for a screen reader and in its title', () => {
    const tree = expand(WaitMark({ n: 3, look: 'dot', more: TEXTS.elsewhere }))
    const [mark] = find(tree, byTestid('wait-mark'))
    expect(mark.props.class).toBe('wait-mark wait-mark--dot')
    expect(text(mark)).toBe('')
    expect(mark.props.title).toBe('3 to sign in your other accounts')
    expect(text(find(tree, classed('sr-only'))[0])).toBe(', 3 to sign in your other accounts')
  })

  it('a chip: its words shown, “in your other accounts” after them for a screen reader on the toggle', () => {
    const tree = expand(WaitMark({ n: 1, look: 'chip', more: TEXTS.elsewhere }))
    const [mark] = find(tree, byTestid('wait-mark'))
    expect(mark.props.class).toBe('wait-mark wait-mark--chip')
    expect(mark.props['aria-hidden']).toBeUndefined()
    expect(text(mark)).toBe('1 to sign')
    expect(text(find(tree, classed('sr-only'))[0])).toBe(' in your other accounts')
    expect(find(expand(WaitMark({ n: 1, look: 'chip' })), classed('sr-only'))).toEqual([])
  })

  it('on the toggle right after the chevron, on the name’s line', () => {
    const safe = soloSafe(owner)
    const tree = expand(Who({ lines: { name: 'Winterlock Wallet', mark: 'sepolia', said: 'Sepolia · ', tip: 'Sepolia' }, address: safe, title: 'switcher__name', chevron: true, after: WaitMark({ n: 3, look: 'count', more: TEXTS.elsewhere }) }))
    const [line] = find(tree, classed('switcher__line'))
    const parts = kids(line).flatMap((k) => (isNode(k) ? [k] : []))
    expect(parts.map((p) => p.props.class)).toEqual(['switcher__name', 'switcher__chevron', 'wait-mark wait-mark--count', 'sr-only'])
  })
})

describe('where it counts', () => {
  const team = (n: number): JoinedSafe[] => Array.from({ length: n }, (_, i) => ({ chain: SEPOLIA, safe: randAddress(), at: i }))

  it('a row its account’s; the toggle the other accounts’, never a hidden one’s; “Show all” those under it', () => {
    const wallet: JoinedSafe = { chain: SEPOLIA, safe: soloSafe(owner), at: 0, solo: true }
    const [a, b, c, d, e] = team(5)
    const hidden = { ...e, hidden: true }
    const list = [wallet, a, b, c, d, hidden]
    const counts = new Map([
      [waitingKey(SEPOLIA, a.safe), 2],
      [waitingKey(SEPOLIA, d.safe), 1],
      [waitingKey(SEPOLIA, e.safe), 4],
      [waitingKey(1, b.safe), 5],
    ])
    expect(waitingKey(SEPOLIA, getAddress(a.safe))).toBe(`${SEPOLIA}:${a.safe.toLowerCase()}`)
    expect([waitsIn(counts, a), waitsIn(counts, b), waitsIn(counts, wallet)]).toEqual([2, 0, 0])
    // from the wallet: every other account; from Safe A: the others only
    const fromWallet = { chain: SEPOLIA, safe: wallet.safe }
    expect(waitsAmong(counts, list, fromWallet)).toBe(3)
    expect(waitsAmong(counts, list, { chain: SEPOLIA, safe: a.safe })).toBe(1)
    expect(waitsAmong(counts, list, null)).toBe(3)
    // "Show all": the Safes past the three used last, the hidden one not counted
    const parts = menuParts(list, owner, fromWallet)
    expect(parts.more.map((s) => s.safe)).toEqual([a.safe, e.safe])
    expect(waitsAmong(counts, parts.more)).toBe(2)
  })

  it('its words', () => {
    expect([TEXTS.toSign(1), TEXTS.toSign(12), TEXTS.elsewhere]).toEqual(['1 to sign', '12 to sign', ' in your other accounts'])
  })
})

describe('the two open choices', () => {
  it('this browser’s settings: on top and the count where none is set; a value not of the choices counts as none', async () => {
    const { db } = await freshDb()
    expect(await waitingLooks(db)).toEqual(FIRST_WAITING_LOOKS)
    expect(FIRST_WAITING_LOOKS).toEqual({ place: 'top', mark: 'count' })
    await putSetting(db, WAITING_PLACE_KEY, 'foot')
    await putSetting(db, MARK_LOOK_KEY, 'chip')
    expect(await waitingLooks(db)).toEqual({ place: 'foot', mark: 'chip' })
    await putSetting(db, WAITING_PLACE_KEY, 'side')
    await putSetting(db, MARK_LOOK_KEY, 'star')
    expect(await waitingLooks(db)).toEqual(FIRST_WAITING_LOOKS)
  })
})

describe('Home’s tokens cut short at the foot', () => {
  const SAFE = randAddress()
  const held = (i: number): Held => ({ token: getAddress(`0x${(0x70 + i).toString(16).padStart(40, '0')}`), symbol: `T${i}`, decimals: 18, balance: 10n ** 18n })
  const other: Held[] = [{ ...held(9), symbol: 'AIRDROP', decimals: 0, balance: 1000n }]
  const list = (n: number, cut?: { open: boolean }) => {
    let turned = 0
    const tree = expand(TokenList({ chain: SEPOLIA, safe: SAFE, eth: 10n ** 18n, usdc: null, usdcToken: null, held: Array.from({ length: n - 1 }, (_, i) => held(i)), other, read: true, ...(cut && { cut: { rows: FOOT_TOKENS, open: cut.open, toggle: () => turned++, id: 'tokens' } }) }))
    return { tree, rows: find(find(tree, byTestid('safe-balance'))[0], byTestid('token-row')).length, more: find(tree, byTestid('tokens-more'))[0], turned: () => turned }
  }

  it(`keeps its first ${FOOT_TOKENS} rows, a button under them names the rest and opens them in place, the folds after them too`, () => {
    const shut = list(5, { open: false })
    expect(shut.rows).toBe(FOOT_TOKENS)
    expect(shut.more.props).toMatchObject({ class: 'disclosure__button pending-more', 'aria-expanded': false, 'aria-controls': 'tokens', 'data-n': 3 })
    expect(text(shut.more)).toBe('Show 3 more tokens')
    expect(find(shut.tree, byTestid('tokens-other'))).toEqual([])
    ;(shut.more.props.onClick as () => void)()
    expect(shut.turned()).toBe(1)
    const open = list(5, { open: true })
    expect(open.rows).toBe(5)
    expect(open.more.props['aria-expanded']).toBe(true)
    expect(text(open.more)).toBe(SHARED.fewerTokens)
    expect(find(open.tree, byTestid('tokens-other'))).toHaveLength(1)
    expect(find(open.tree, byTestid('safe-balance'))[0].props.id).toBe('tokens')
  })

  it('a list of one row more stays whole, as does a list with no cut', () => {
    for (const t of [list(FOOT_TOKENS + 1, { open: false }), list(12)]) {
      expect(t.more).toBeUndefined()
      expect(find(t.tree, byTestid('tokens-other'))).toHaveLength(1)
    }
    expect(list(FOOT_TOKENS + 1, { open: false }).rows).toBe(FOOT_TOKENS + 1)
    expect(list(12).rows).toBe(12)
  })
})

describe('the design copy', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('the marks in the toolbar count’s amber, ringed in the ground; on a round action at the disc’s rim; the block’s heading as Activity’s day', () => {
    expect(rule('.wait-mark')).toContain('background: var(--state-amber)')
    expect(rule('.wait-mark')).toContain('color: var(--state-amber-ink)')
    expect(rule('.wait-mark')).toContain('border: var(--rule-w) solid var(--surface)')
    for (const look of ['dot', 'count', 'chip']) rule(`.wait-mark--${look}`)
    expect(rule('.wallet-action > .wait-mark:not(.wait-mark--chip)')).toContain('position: absolute')
    expect(rule('.pending-block__head')).toContain('font-family: var(--font-display)')
    expect(rule('.pending-block__line')).toContain('flex-wrap: wrap')
    expect(rule('.pending-more')).toContain('align-self: flex-start')
  })
})

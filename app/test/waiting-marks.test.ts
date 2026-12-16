// What waits, from Max's notes of 15 Dec (design/components.css, 51): the count badge, the one mark
// that something waits for this browser's signer (screens/switcher.tsx, WaitMark), where it counts
// (lib/account-menu.ts: an account's row, the toggle's other accounts, "Show all"), and the design
// copy's rules for it, Home's block and the spacing they follow (design/README.md, "Spacing").
// Nothing here renders preact: the components are called as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { TEXTS, menuParts, waitsAmong, waitsIn, waitsOnOthers } from '../src/lib/account-menu'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import type { JoinedSafe } from '../src/lib/safe-list'
import { soloSafe } from '../src/lib/solo'
import { waitingKey } from '../src/lib/waiting-badge'
import { WaitMark, Who } from '../src/screens/switcher'
import { randAddress } from './helpers'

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

describe('the count badge', () => {
  it('the number, aria-hidden, its words for a screen reader and in its title; 99+ past 99', () => {
    const tree = expand(WaitMark({ n: 2 }))
    const [badge] = find(tree, byTestid('wait-mark'))
    expect(badge.props.class).toBe('count-badge')
    expect(badge.props['aria-hidden']).toBe('true')
    expect(badge.props.title).toBe('2 to sign')
    expect(text(badge)).toBe('2')
    expect(text(find(tree, classed('sr-only'))[0])).toBe(', 2 to sign')
    expect(text(find(expand(WaitMark({ n: 120 })), byTestid('wait-mark'))[0])).toBe('99+')
  })

  it('on the toggle: “in your other accounts” after its words', () => {
    const tree = expand(WaitMark({ n: 3, more: TEXTS.elsewhere }))
    expect(find(tree, byTestid('wait-mark'))[0].props.title).toBe('3 to sign in your other accounts')
    expect(text(find(tree, classed('sr-only'))[0])).toBe(', 3 to sign in your other accounts')
  })

  it('on the toggle right after the chevron, on the name’s line', () => {
    const safe = soloSafe(owner)
    const tree = expand(Who({ lines: { name: 'Winterlock Wallet', chains: [SEPOLIA], said: 'Sepolia · ' }, address: safe, title: 'switcher__name', chevron: true, after: WaitMark({ n: 3, more: TEXTS.elsewhere }) }))
    const [line] = find(tree, classed('switcher__line'))
    const parts = kids(line).flatMap((k) => (isNode(k) ? [k] : []))
    expect(parts.map((p) => p.props.class)).toEqual(['switcher__name', 'switcher__chevron', 'count-badge', 'sr-only'])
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

  it('the toggle: the chosen Safe on another of its networks isn’t another account; what waits there counts on its Home’s Activity badge alone (#278)', () => {
    const BASE = 8453
    const [a, b] = team(2)
    const list = [a, { ...a, chain: BASE }, b]
    const counts = new Map([
      [waitingKey(SEPOLIA, a.safe), 2],
      [waitingKey(BASE, a.safe), 3],
      [waitingKey(SEPOLIA, b.safe), 1],
    ])
    // on Safe A's Home, on either network: B's alone; from B, A's on both networks
    expect(waitsAmong(counts, list, { chain: SEPOLIA, safe: a.safe })).toBe(1)
    expect(waitsAmong(counts, list, { chain: BASE, safe: getAddress(a.safe) })).toBe(1)
    expect(waitsAmong(counts, list, { chain: SEPOLIA, safe: b.safe })).toBe(5)
    // each transaction on one badge: A's Home on Sepolia reads its own queue (2), its Activity badge
    // adds Base’s (3), the toggle B's (1)
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: BASE, as: BASE })
    try {
      expect(waitsOnOthers(counts, SEPOLIA, a.safe)).toBe(3)
      expect(2 + waitsOnOthers(counts, SEPOLIA, a.safe) + waitsAmong(counts, list, { chain: SEPOLIA, safe: a.safe })).toBe(6)
    } finally {
      NETWORKS_STAND_IN.length = 0
    }
  })

  it('its words', () => {
    expect([TEXTS.toSign(1), TEXTS.toSign(12), TEXTS.elsewhere]).toEqual(['1 to sign', '12 to sign', ' in your other accounts'])
  })
})

describe('the design copy', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('the count badge in the toolbar count’s amber, ringed in the ground, at the disc’s rim on a round action; the dot and the chip gone', () => {
    expect(rule('.count-badge')).toContain('background: var(--state-amber)')
    expect(rule('.count-badge')).toContain('color: var(--state-amber-ink)')
    expect(rule('.count-badge')).toContain('border: var(--rule-w) solid var(--surface)')
    expect(rule('.wallet-action > .count-badge')).toContain('position: absolute')
    expect(css).not.toContain('.wait-mark')
  })

  it('Home’s block on top only: its heading at the label size, the count and Review 12 px apart on one line, Review and its chevron never apart', () => {
    expect(rule('.pending-block__head')).toContain('font-size: var(--text-label)')
    expect(rule('.pending-block__line')).toContain('gap: var(--space-2) var(--space-3)')
    expect(rule('.pending-block__review')).toContain('white-space: nowrap')
    expect(css).not.toContain('.pending-more')
  })

  it('less space under Home’s block (Q104): the tokens 8 px under its row’s tint, the chip 28 px over the first token’s logo, where 40 stood', () => {
    expect(rule('.pending-block + .token-list')).toContain('margin-block-start: calc(-1 * var(--space-3))')
    // the block right before the tokens, which open with their list
    const home = readFileSync(new URL('../src/screens/safe-home.tsx', import.meta.url), 'utf8')
    expect(home).toMatch(/\{waitingBlock\}\s*\{loadError && <p class="error">\{loadError\}<\/p>\}\s*\{aview && <TokenList /)
    const shared = readFileSync(new URL('../src/screens/safe-shared.tsx', import.meta.url), 'utf8')
    expect(shared).toMatch(/return \(\s*<>\s*<ul class="list token-list" aria-label="Tokens"/)
    // the ground from the chip to the first logo: the block's row under the chip, the screen's gap
    // less what the list takes back, the token row over its logo
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const styles = readFileSync(new URL('../src/styles.css', import.meta.url), 'utf8')
    const space = (n: number) => Number(new RegExp(`--space-${n}: (\\d+)px;`).exec(tokens)![1])
    const gap = Number(/\n\.body \{[^}]*gap: var\(--space-(\d)\)/.exec(styles)![1])
    expect(rule('.list-row')).toContain('padding: var(--space-3) var(--space-2);')
    expect(rule('.token-list .token-row')).toContain('padding-block: var(--space-2);')
    expect(space(3) + space(gap) + space(2)).toBe(40)
    expect(space(3) + (space(gap) - space(3)) + space(2)).toBe(28)
  })

  it('less space under the heading (Q135): the row’s ground over the count 8 px, so the chip 12 px under the heading’s line, where 16 stood; the 12 under it kept', () => {
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const space = (n: number) => Number(new RegExp(`--space-${n}: (\\d+)px;`).exec(tokens)![1])
    const row = rule('.pending-block .list-row')
    expect(row).toContain('padding-block-start: var(--space-2);')
    expect(row).not.toMatch(/padding(-block)?(-end)?:/)
    expect(rule('.pending-block')).toContain('gap: var(--space-1);')
    expect(rule('.list-row')).toContain('padding: var(--space-3) var(--space-2);')
    expect(space(1) + space(2)).toBe(12)
    expect(space(1) + space(3)).toBe(16)
  })

  it('the spacing rules: a row’s side and chevron beside its words; on night rules only between rows; 8 px before a mark in the switcher', () => {
    expect(rule('.list-row:has(> :is(.list-row__side, .list-row__chevron))')).toContain('grid-template-columns: minmax(0, 1fr) auto')
    expect(rule('.stratum--night :is(.list, .kv)')).toContain('border-top: 0')
    expect(css).toContain('.stratum--night .list > li:last-child > :is(.list-row, .list__state),')
    expect(rule(':is(.switcher__line, .switcher__all) > :is(.state-mark, .switcher__tag, .count-badge)')).toContain('margin-inline-start: var(--space-1)')
  })
})

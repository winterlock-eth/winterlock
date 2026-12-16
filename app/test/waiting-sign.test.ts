// The waiting screen's mark of what waits for your signature (Max's note of 16 Dec on Q148;
// design/components.css, 51): each entry that waits for your signer in a box of its own in To sign's
// tint, its hint at the end of its first line in three looks to compare (the setting
// waiting:signLook, lib/wallet-view.ts), what waits on the others a plain row; the design copy's
// rules and the play states that show each look. Nothing here renders preact: the head is called as
// a function and its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { describe, expect, it } from 'vitest'
import { pendingGroups, waitPlace } from '../src/lib/activity'
import { safeView } from '../src/lib/safe-view'
import { getSafeAccount, openDb, putSetting } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { SIGN_LOOKS, SIGN_LOOK_KEY, type SignLook, signLook } from '../src/lib/wallet-view'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { EntryHead, entryClass } from '../src/screens/safe-home'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const expand = (n: unknown): unknown => {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const els = (n: unknown): Node[] => kids(n).filter(isNode)
const head = (p: Parameters<typeof EntryHead>[0]) => expand(EntryHead(p)) as Node

describe('the setting', () => {
  it('the dot where none is set, or one it doesn’t know; the chip and the bar where set', async () => {
    expect([SIGN_LOOK_KEY, SIGN_LOOKS]).toEqual(['waiting:signLook', ['dot', 'chip', 'bar']])
    const db = await openDb(new IDBFactory())
    expect(await signLook(db)).toBe('dot')
    for (const l of ['chip', 'bar', 'dot'] as const) {
      await putSetting(db, SIGN_LOOK_KEY, l)
      expect(await signLook(db)).toBe(l)
    }
    await putSetting(db, SIGN_LOOK_KEY, 'glow')
    expect(await signLook(db)).toBe('dot')
  })
})

describe('an entry', () => {
  it('one that waits for your signature in its box, in each look; the others plain', () => {
    expect(SIGN_LOOKS.map((l) => entryClass(true, l))).toEqual(['entry queue-sign queue-sign--dot', 'entry queue-sign queue-sign--chip', 'entry queue-sign queue-sign--bar'])
    for (const l of SIGN_LOOKS) expect(entryClass(false, l)).toBe('entry')
  })

  it('a plain entry’s first line: its nonce, as before', () => {
    for (const l of SIGN_LOOKS) {
      const h = head({ nonce: 5n, sign: false, look: l })
      expect(h.props.class).toBe('list-row__eyebrow')
      expect(text(h)).toBe('Nonce 5')
      expect(els(h).map((e) => e.props.class)).toEqual(['mono'])
    }
  })

  it('the dot and the bar: the nonce, then the amber dot at the line’s end, “Your signature” for a screen reader, a space before it', () => {
    for (const l of ['dot', 'bar'] as SignLook[]) {
      const h = head({ nonce: 3n, sign: true, look: l })
      expect(h.props.class, l).toBe('list-row__eyebrow queue-sign__head')
      const [nonce, space, ...rest] = kids(h)
      expect(text(nonce), l).toBe('Nonce 3')
      expect(space, l).toBe(' ')
      const [dot, words] = rest as Node[]
      expect([dot.props.class, dot.props['aria-hidden'], kids(dot)], l).toEqual(['queue-sign__dot', 'true', []])
      expect([words.props.class, text(words)], l).toEqual(['sr-only', 'Your signature'])
      expect(text(h), l).toBe('Nonce 3 Your signature')
    }
  })

  it('the chip: the nonce, then “Your signature” in the amber chip with its glyph', () => {
    const h = head({ nonce: 4n, sign: true, look: 'chip' })
    expect(h.props.class).toBe('list-row__eyebrow queue-sign__head')
    const [nonce, space, chip] = kids(h) as [Node, string, Node]
    expect(text(nonce)).toBe('Nonce 4')
    expect(space).toBe(' ')
    expect(chip.props.class).toBe('state-mark state-mark--chip queue-sign__chip')
    expect((kids(chip)[0] as Node).props.class).toBe('state-mark__glyph')
    expect(text(chip)).toBe('Your signature')
    expect(text(h)).toBe('Nonce 4 Your signature')
  })

  it('the waiting screen marks the entries To sign counts, in the look read', () => {
    const home = readFileSync(new URL('../src/screens/safe-home.tsx', import.meta.url), 'utf8')
    expect(home).toContain('<li class={entryClass(!!grouped?.toSign.includes(it), mark)}>')
    expect(home).toContain('<EntryHead nonce={it.tx.nonce} sign={!!grouped?.toSign.includes(it)} look={mark} />')
    expect(home).toContain('signLook(app.env.db).then(setMark)')
  })
})

describe('the design copy', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('the box: the row’s area in To sign’s tint, 4 px of ground round it, no rule under its row', () => {
    expect(rule('.list > .queue-sign')).toContain('background: var(--tint-amber);')
    expect(rule('.list > .queue-sign')).toContain('border-radius: var(--radius);')
    expect(rule('.activity__group--to-sign')).toContain('background: var(--tint-amber);')
    expect(css).toContain('\n.list > li + .queue-sign,\n.list > .queue-sign + li {\n  margin-block-start: var(--space-1);')
    expect(rule('.list > .queue-sign > .list-row')).toContain('border-bottom: 0;')
  })

  it('the hint: the first line’s end; the dot the badge’s amber, 8 px; the chip the amber chip; the bar the amber bar on the leading edge', () => {
    expect(rule('.queue-sign__head')).toContain('justify-content: space-between;')
    const dot = rule('.queue-sign__dot')
    for (const d of ['width: var(--space-2);', 'height: var(--space-2);', 'border-radius: var(--radius-round);', 'background: var(--state-amber);']) expect(dot).toContain(d)
    expect(rule('.count-badge')).toContain('background: var(--state-amber);')
    expect(rule('.queue-sign__chip')).toContain('color: var(--text-amber);')
    expect(rule('.queue-sign__chip')).toContain('border-color: var(--state-amber);')
    expect(rule('.list > .queue-sign--bar')).toContain('border-inline-start: var(--rule-w-strong) solid var(--bar-amber);')
    // the chip's colours after the chip's own rule, so they win at the same weight
    expect(css.indexOf('\n.queue-sign__chip {')).toBeGreaterThan(css.indexOf('\n.state-mark--chip {'))
  })
})

describe('the play states', () => {
  async function seeded(id: string) {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await STATES.find((s) => s.id === id)!.seed?.(db, w)
    return { db, env: { db, core: w.core }, dev: (await getSafeAccount(db))! }
  }

  it('one for each look, on the waiting screen: the two transfers in their boxes, the site’s call you signed a plain row', async () => {
    for (const l of SIGN_LOOKS) {
      const id = `pending-sign-${l}`
      expect(STATES.find((s) => s.id === id)?.route, id).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
      const st = await seeded(id)
      expect(await waitPlace(st.db), id).toBe('history')
      expect(await signLook(st.db), id).toBe(l)
      const v = await safeView(st.env, st.dev, CHAIN, SAFE)
      const q = await queue(st.env, st.dev, CHAIN, SAFE, v.state.nonce)
      const toSign = pendingGroups(q.items, v.state.threshold, v.isOwner).toSign
      expect(
        q.items.map((it) => [Number(it.tx.nonce), it.confirmations, it.mine, entryClass(toSign.includes(it), l)]),
        id,
      ).toEqual([
        [3, 1, false, `entry queue-sign queue-sign--${l}`],
        [4, 1, false, `entry queue-sign queue-sign--${l}`],
        [5, 1, true, 'entry'],
      ])
    }
  })

  it('the waiting screen’s other states show the dot, the look where none is set', async () => {
    for (const id of ['waiting', 'pending-a-review', 'pending-b-review']) {
      expect(STATES.find((s) => s.id === id)?.route, id).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
      expect(await signLook((await seeded(id)).db), id).toBe('dot')
    }
  })
})

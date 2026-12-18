// The waiting screen's marks (Max's notes of 16 Dec on Q148 and Q157; design/components.css, 51):
// each entry that waits for your signer in a box of its own in the amber tint, the amber dot at the
// end of its first line; each that waits on the other signers a plain row, "waiting" in the pending
// chip where the dot sits on yours; the design copy's rules and the play state that shows them. Nothing here renders preact: the head is called as
// a function and its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { describe, expect, it } from 'vitest'
import { pendingGroups } from '../src/lib/activity'
import { safeView } from '../src/lib/safe-view'
import { getSafeAccount, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { EntryHead, entryClass, entryMark } from '../src/screens/safe-home'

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

describe('an entry', () => {
  it('its mark: yours where To sign counts it; “waiting” where it is sound and short of the threshold; none where fully signed or broken', () => {
    expect(entryMark({ hashOk: true, confirmations: 1 }, true, 2)).toBe('sign')
    expect(entryMark({ hashOk: true, confirmations: 1 }, false, 2)).toBe('wait')
    expect(entryMark({ hashOk: true, confirmations: 2 }, false, 2)).toBe(null)
    expect(entryMark({ hashOk: false, confirmations: 0 }, false, 2)).toBe(null)
    expect(entryMark({ hashOk: true, confirmations: 0 }, false, undefined)).toBe(null)
  })

  it('one that waits for your signature in its box; the others plain', () => {
    expect(entryClass('sign')).toBe('entry queue-sign')
    expect(entryClass('wait')).toBe('entry')
    expect(entryClass(null)).toBe('entry')
  })

  it('a plain entry’s first line: its nonce, as before', () => {
    const h = head({ nonce: 5n, mark: null })
    expect(h.props.class).toBe('list-row__eyebrow')
    expect(text(h)).toBe('Nonce 5')
    expect(els(h).map((e) => e.props.class)).toEqual(['mono'])
  })

  it('yours: the nonce, then the amber dot at the line’s end, “Your signature” for a screen reader, a space before it', () => {
    const h = head({ nonce: 3n, mark: 'sign' })
    expect(h.props.class).toBe('list-row__eyebrow queue-head')
    const [nonce, space, ...rest] = kids(h)
    expect(text(nonce)).toBe('Nonce 3')
    expect(space).toBe(' ')
    const [dot, words] = rest as Node[]
    expect([dot.props.class, dot.props['aria-hidden'], kids(dot)]).toEqual(['queue-sign__dot', 'true', []])
    expect([words.props.class, text(words)]).toEqual(['sr-only', 'Your signature'])
    expect(text(h)).toBe('Nonce 3 Your signature')
  })

  it('one on the other signers: the nonce, then “waiting” in the pending chip with its glyph, where the dot sits on yours (Q157)', () => {
    const h = head({ nonce: 5n, mark: 'wait' })
    expect(h.props.class).toBe('list-row__eyebrow queue-head')
    const [nonce, space, chip] = kids(h) as [Node, string, Node]
    expect(text(nonce)).toBe('Nonce 5')
    expect(space).toBe(' ')
    expect(chip.props.class).toBe('state-mark state-mark--pending state-mark--chip queue-wait__chip')
    expect((kids(chip)[0] as Node).props.class).toBe('state-mark__glyph')
    expect(text(chip)).toBe('waiting')
    expect(text(h)).toBe('Nonce 5 waiting')
  })

  it('the waiting screen marks each entry by what To sign counts and the Safe’s threshold; the look’s setting is gone', () => {
    const home = readFileSync(new URL('../src/screens/safe-home.tsx', import.meta.url), 'utf8')
    expect(home).toContain('<li class={entryClass(entryMark(it, !!grouped?.toSign.includes(it), state?.threshold))}>')
    expect(home).toContain('<EntryHead nonce={it.tx.nonce} mark={entryMark(it, !!grouped?.toSign.includes(it), state?.threshold)} />')
    expect(home).not.toContain('signLook')
    const view = readFileSync(new URL('../src/lib/wallet-view.ts', import.meta.url), 'utf8')
    expect(view).not.toContain('waiting:signLook')
  })
})

describe('the design copy', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }

  it('the box: the row’s area in the amber tint, 4 px of ground round it, no rule under its row', () => {
    expect(rule('.list > .queue-sign')).toContain('background: var(--tint-amber);')
    expect(rule('.list > .queue-sign')).toContain('border-radius: var(--radius);')
    expect(css).toContain('\n.list > li + .queue-sign,\n.list > .queue-sign + li {\n  margin-block-start: var(--space-1);')
    expect(rule('.list > .queue-sign > .list-row')).toContain('border-bottom: 0;')
  })

  it('the mark at the first line’s end: the dot the badge’s amber, 8 px; “waiting” the pending chip with Home’s stronger violet rule; the chip and the bar looks gone', () => {
    expect(rule('.queue-head')).toContain('justify-content: space-between;')
    const dot = rule('.queue-sign__dot')
    for (const d of ['width: var(--space-2);', 'height: var(--space-2);', 'border-radius: var(--radius-round);', 'background: var(--state-amber);']) expect(dot).toContain(d)
    expect(rule('.count-badge')).toContain('background: var(--state-amber);')
    expect(rule('.queue-wait__chip')).toContain('border-color: var(--bar-violet);')
    expect(rule('.queue-wait__chip')).not.toContain('color: var(--text')
    // the chip's rule after the chip's own, so it wins at the same weight
    expect(css.indexOf('\n.queue-wait__chip {')).toBeGreaterThan(css.indexOf('\n.state-mark--chip {'))
    for (const gone of ['.queue-sign__chip', '.queue-sign--bar', '.queue-sign--dot', '.queue-sign__head']) expect(css, gone).not.toContain(gone)
  })

  it('one row height: “waiting” hangs into the row’s padding, its margins taking back what the chip stands over the first line, so its row keeps the dot rows’ height', () => {
    expect(rule('.queue-wait__chip')).toContain('margin-block: calc((var(--text-small) * var(--leading-small) - var(--space-4) - 2 * var(--space-1) - 2 * var(--rule-w)) / 2);')
    // what the margins take back is the chip's own height: its glyph, its padding and its rule
    expect(rule('.state-mark__glyph')).toContain('height: var(--space-4);')
    expect(rule('.state-mark--chip')).toContain('padding: var(--space-1) var(--space-2) var(--space-1) var(--space-1);')
    expect(rule('.state-mark--chip')).toContain('border: var(--rule-w) solid currentColor;')
    expect(rule('.list-row__eyebrow')).toContain('line-height: var(--leading-small);')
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

  it('Review’s list: the two transfers in their boxes with the dot, the site’s call you signed with “waiting”; the looks’ states are gone', async () => {
    expect(STATES.find((s) => s.id === 'pending-a-review')?.route).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
    const st = await seeded('pending-a-review')
    const v = await safeView(st.env, st.dev, CHAIN, SAFE)
    const q = await queue(st.env, st.dev, CHAIN, SAFE, v.state.nonce)
    const toSign = pendingGroups(q.items, v.state.threshold, v.isOwner).toSign
    expect(q.items.map((it) => [Number(it.tx.nonce), it.confirmations, it.mine, entryMark(it, toSign.includes(it), v.state.threshold)])).toEqual([
      [3, 1, false, 'sign'],
      [4, 1, false, 'sign'],
      [5, 1, true, 'wait'],
    ])
    for (const id of ['pending-sign-dot', 'pending-sign-chip', 'pending-sign-bar']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
  })
})

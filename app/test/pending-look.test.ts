// Home's count of what waits once A is picked (Max's notes of 16 Dec on Q135 and Q147;
// design/components.css, 51): a chip for each, the look, or the line, kept for now (the setting
// home:pendingLook, lib/wallet-view.ts), the pending chip's rule the stronger violet, and the pending
// chip where nothing waits for your signature; the play states that show them, read as Home reads
// them. Nothing here renders preact: the count is called as a function and its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { describe, expect, it } from 'vitest'
import { pendingGroups, readPendingOn, waitPlace, waitShown } from '../src/lib/activity'
import { safeView } from '../src/lib/safe-view'
import { getSafeAccount, openDb, putSetting } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { PENDING_LOOKS, PENDING_LOOK_KEY, pendingLook, showWaiting } from '../src/lib/wallet-view'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { PendingCount } from '../src/screens/safe-home'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const expand = (n: unknown): unknown => {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const count = (p: Parameters<typeof PendingCount>[0]) => expand(PendingCount(p)) as Node

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  return { db, env: { db, core: w.core }, dev: (await getSafeAccount(db))! }
}

/** What waits on the team Safe, as Home reads its queue: To sign's and Waiting's counts. */
async function homeCounts(s: Awaited<ReturnType<typeof seeded>>) {
  const v = await safeView(s.env, s.dev, CHAIN, SAFE)
  const q = await queue(s.env, s.dev, CHAIN, SAFE, v.state.nonce)
  const g = pendingGroups(q.items, v.state.threshold, v.isOwner)
  return { toSign: g.toSign.length, waiting: g.waiting.length, pending: q.items.length }
}

describe('the count’s look (Q135)', () => {
  it('the setting: the chips where none is set, or one it doesn’t know (Q147); the line where set', async () => {
    expect([PENDING_LOOK_KEY, PENDING_LOOKS]).toEqual(['home:pendingLook', ['chips', 'line']])
    const db = await openDb(new IDBFactory())
    expect(await pendingLook(db)).toBe('chips')
    await putSetting(db, PENDING_LOOK_KEY, 'line')
    expect(await pendingLook(db)).toBe('line')
    await putSetting(db, PENDING_LOOK_KEY, 'squares')
    expect(await pendingLook(db)).toBe('chips')
  })

  it('a chip for each, where there is some: “2 to sign” in amber, then “1 waiting” in the pending chip, a space between them', () => {
    const both = count({ split: true, chips: true, toSign: 2, waiting: 1 })
    expect(both.props.class).toBe('pending-block__counts')
    expect([both.props['data-testid'], both.props['data-to-sign'], both.props['data-waiting']]).toEqual(['pending-count', 2, 1])
    const [sign, space, wait] = kids(both) as [Node, string, Node]
    expect([sign.props.class, text(sign)]).toEqual(['state-mark state-mark--chip pending-block__sign', '2 to sign'])
    expect(space).toBe(' ')
    expect([wait.props.class, text(wait)]).toEqual(['state-mark state-mark--pending state-mark--chip', '1 waiting'])
    for (const c of [sign, wait]) expect((kids(c)[0] as Node).props.class).toBe('state-mark__glyph')
    expect(text(both)).toBe('2 to sign 1 waiting')
    // one count, one chip
    const mine = kids(count({ split: true, chips: true, toSign: 2, waiting: 0 })) as Node[]
    expect(mine.map((c) => [c.props.class, text(c)])).toEqual([['state-mark state-mark--chip pending-block__sign', '2 to sign']])
    const others = kids(count({ split: true, chips: true, toSign: 0, waiting: 1 })) as Node[]
    expect(others.map((c) => [c.props.class, text(c)])).toEqual([['state-mark state-mark--pending state-mark--chip', '1 waiting']])
    // today's groups say every entry together, whatever the look
    expect(text(count({ split: false, chips: true, toSign: 2, waiting: 1 }))).toBe('3 waiting')
  })

  it('the design copy: the chips 8 px apart, two items of one group, the amber rule reaching the first; Review 12 px after them', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (selector: string) => {
      const at = css.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return css.slice(at, css.indexOf('}', at))
    }
    expect(rule('.pending-block__counts')).toContain('gap: var(--space-2);')
    expect(rule('.pending-block__counts')).toContain('flex-wrap: wrap;')
    expect(rule('.pending-block__line')).toContain('gap: var(--space-2) var(--space-3);')
    expect(css).not.toContain('.pending-block__line > .pending-block__sign')
    // the pending chip's rule the stronger violet, a bar's on the stratum, so it pairs with the
    // amber chip's (Q147); its words the pending mark's ink, as before
    expect(rule('.pending-block__line .state-mark--pending.state-mark--chip')).toContain('border-color: var(--bar-violet);')
    expect(rule('.pending-block__line .state-mark--pending.state-mark--chip')).not.toContain('color: var(--text')
    expect(rule('.pending-block__line .pending-block__sign')).toContain('border-color: var(--state-amber);')
    // --bar-violet: --state-violet on night, 3.3:1
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const night = tokens.slice(tokens.indexOf('\n.stratum--night {'))
    expect(night.slice(0, night.indexOf('}'))).toContain('--bar-violet: var(--state-violet);')
  })
})

describe('the play states', () => {
  it('A picked (Q135): nothing to sign, the pending chip; a chip for each, with both counts and with waiting only; the line with both, kept for now', async () => {
    const want = [
      ['pending-a-line', 'line', { toSign: 2, waiting: 1, pending: 3 }, [['state-mark state-mark--chip pending-block__sign', '2 to sign · 1 waiting']]],
      ['pending-a-waiting', 'line', { toSign: 0, waiting: 1, pending: 1 }, [['state-mark state-mark--pending state-mark--chip', '1 waiting']]],
      ['pending-a-chips', 'chips', { toSign: 2, waiting: 1, pending: 3 }, [['state-mark state-mark--chip pending-block__sign', '2 to sign'], ['state-mark state-mark--pending state-mark--chip', '1 waiting']]],
      ['pending-a-chips-waiting', 'chips', { toSign: 0, waiting: 1, pending: 1 }, [['state-mark state-mark--pending state-mark--chip', '1 waiting']]],
    ] as const
    for (const [id, look, counts, chips] of want) {
      const s = STATES.find((x) => x.id === id)
      expect(s?.route, id).toBe('/')
      const st = await seeded(id)
      expect(await waitPlace(st.db), id).toBe('history')
      expect(await pendingLook(st.db), id).toBe(look)
      expect(await homeCounts(st), id).toEqual(counts)
      expect(showWaiting(counts.pending, false)).toBe(true)
      const c = count({ split: waitShown('history').split, chips: look === 'chips', toSign: counts.toSign, waiting: counts.waiting })
      const shown = look === 'chips' ? (kids(c) as Node[]).filter(isNode) : [c]
      expect(shown.map((x) => [x.props.class, text(x)]), id).toEqual(chips)
      // the waiting one is the site's call you signed, 1 of 2, as Review's list shows it
      const read = await readPendingOn(st.env, st.dev, CHAIN, SAFE)
      if ('failed' in read) throw new Error('the queue didn’t answer')
      expect(read.waiting.map((r) => [r.kind, r.signed, r.of]), id).toEqual([['call', 1, 2]])
      expect(read.toSign.length, id).toBe(counts.toSign)
    }
  })
})

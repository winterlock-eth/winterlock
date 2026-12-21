// Where waiting transactions live, A, picked (Q126, Q148; design/components.css, 39 and 51):
// Activity is History alone; what waits is on Home's block, its count said apart (lib/activity.ts,
// pendingGroups, pendingWords), in amber where something waits for your signature, and on the
// waiting screen; no badge on Home's Activity. B, the groups before A and their setting are gone.
// The counts on the team Safe's play states, read as Home and Activity read them. Nothing here
// renders preact: the count is called as a function and its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { pendingGroups, pendingWords, readActivity } from '../src/lib/activity'
import { safeView } from '../src/lib/safe-view'
import { getSafeAccount, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { showWaiting } from '../src/lib/wallet-view'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { PendingCount } from '../src/screens/safe-home'

afterEach(() => vi.unstubAllGlobals())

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

describe('the counts', () => {
  const item = (confirmations: number, mine = false, hashOk = true) => ({ confirmations, mine, hashOk })

  it('to sign: what waits for your signature; waiting: what waits on the others, or is signed enough to be sent', () => {
    const items = [item(1), item(1, true), item(2), item(0, false, false), item(0)]
    const g = pendingGroups(items, 2, true)
    expect(g.toSign).toEqual([items[0], items[4]])
    // yours signed, signed enough, and one whose fields don't hash
    expect(g.waiting).toEqual([items[1], items[2], items[3]])
    // not a signer: nothing waits for you
    expect(pendingGroups(items, 2, false)).toEqual({ toSign: [], waiting: items })
  })

  it('the words: each count only where there is some', () => {
    expect(pendingWords({ toSign: 2, waiting: 1 })).toBe('2 to sign · 1 waiting')
    expect(pendingWords({ toSign: 2, waiting: 0 })).toBe('2 to sign')
    expect(pendingWords({ toSign: 0, waiting: 1 })).toBe('1 waiting')
    expect(pendingWords({ toSign: 0, waiting: 0 })).toBe('')
  })
})

describe('Home’s count', () => {
  it('the design copy: the amber chip’s words in the text amber, its rule in the badge’s amber; no badge on Home’s Activity', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const at = css.indexOf('\n.pending-block__line .pending-block__sign {')
    expect(at).toBeGreaterThan(-1)
    const rule = css.slice(at, css.indexOf('}', at))
    expect(rule).toContain('color: var(--text-amber);')
    expect(rule).toContain('border-color: var(--state-amber);')
    const home = readFileSync(new URL('../src/screens/safe-home.tsx', import.meta.url), 'utf8')
    expect(home).not.toContain('WaitMark')
    expect(home).toContain('{queueReading ? <CountReading /> : pendingAll > 0 && <PendingCount toSign={across.toSign} waiting={across.waiting} />}')
  })
})

describe('the play states', () => {
  it('A: Home, the list Review opens and Activity on the team Safe, and Home with nothing waiting; B’s states are gone', () => {
    const route = (s: string) => STATES.find((x) => x.id === `pending-a-${s}`)?.route
    expect([route('home'), route('review'), route('activity'), route('none')]).toEqual(['/', `/safe/${CHAIN}/${SAFE}/waiting`, `/safe/${CHAIN}/${SAFE}/activity`, '/'])
    for (const s of ['home', 'review', 'activity', 'none']) expect(STATES.find((x) => x.id === `pending-b-${s}`), s).toBeUndefined()
  })

  it('A: 2 to sign and 1 waiting on Home’s block; History on Activity', async () => {
    for (const s of ['home', 'review', 'activity']) {
      const st = await seeded(`pending-a-${s}`)
      expect(await homeCounts(st), s).toEqual({ toSign: 2, waiting: 1, pending: 3 })
      expect(showWaiting(3, false)).toBe(true)
      expect(text(count({ toSign: 2, waiting: 1 }))).toBe('2 to sign 1 waiting')
      const h = await readActivity(st.db, CHAIN, SAFE)
      expect(h.status === 'ok' && h.entries.length).toBe(6)
    }
  })

  it('A, nothing waiting: no block on Home, History on Activity', async () => {
    const st = await seeded('pending-a-none')
    expect(await homeCounts(st)).toEqual({ toSign: 0, waiting: 0, pending: 0 })
    expect(showWaiting(0, false)).toBe(false)
    const h = await readActivity(st.db, CHAIN, SAFE)
    expect(h.status === 'ok' && h.entries.length).toBe(6)
  })
})

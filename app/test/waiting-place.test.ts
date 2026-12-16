// Where waiting transactions live, two options to compare (Q126; design/components.css, 39 and
// 51): the setting activity:waitPlace and what each place shows where (lib/activity.ts, waitPlace,
// waitShown, pendingShown, pendingWords): today's groups; A, Activity To sign over history (Q135); B,
// Activity history plus Waiting; in A and B Home's count said apart, in amber where something waits for your
// signature, and no badge on Home's Activity. The counts on the team Safe's play states, read as
// Home and Activity read them. Nothing here renders preact: the count is called as a function and
// its tree walked.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { WAIT_PLACES, WAIT_PLACE_KEY, type WaitPlace, pendingGroups, pendingShown, pendingWords, readActivity, readPendingOn, waitPlace, waitShown } from '../src/lib/activity'
import { adminSafeView } from '../src/lib/admin-flows'
import { getAdminDevice, openDb, putSetting } from '../src/lib/db'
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
  return { db, env: { db, core: w.core }, dev: (await getAdminDevice(db))! }
}

/** What waits on the team Safe, as Home reads its queue: To sign's and Waiting's counts. */
async function homeCounts(s: Awaited<ReturnType<typeof seeded>>) {
  const v = await adminSafeView(s.env, s.dev, CHAIN, SAFE)
  const q = await queue(s.env, s.dev, CHAIN, SAFE, v.state.nonce)
  const g = pendingGroups(q.items, v.state.threshold, v.isOwner)
  return { toSign: g.toSign.length, waiting: g.waiting.length, pending: q.items.length }
}

describe('the setting', () => {
  it('today’s groups where none is set, or one it doesn’t know; A and B where set', async () => {
    expect([WAIT_PLACE_KEY, WAIT_PLACES]).toEqual(['activity:waitPlace', ['groups', 'history', 'waiting']])
    const db = await openDb(new IDBFactory())
    expect(await waitPlace(db)).toBe('groups')
    for (const p of ['history', 'waiting', 'groups'] as const) {
      await putSetting(db, WAIT_PLACE_KEY, p)
      expect(await waitPlace(db)).toBe(p)
    }
    await putSetting(db, WAIT_PLACE_KEY, 'home')
    expect(await waitPlace(db)).toBe('groups')
  })

  it('what each shows where: today both groups on Activity and the badge; A To sign alone; B Waiting alone; A and B the count apart on Home, no badge', () => {
    expect(waitShown('groups')).toEqual({ toSign: true, waiting: true, split: false, badge: true })
    expect(waitShown('history')).toEqual({ toSign: true, waiting: false, split: true, badge: false })
    expect(waitShown('waiting')).toEqual({ toSign: false, waiting: true, split: true, badge: false })
  })
})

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
  it('today: every entry together in the pending chip', () => {
    const c = count({ split: false, toSign: 2, waiting: 1 })
    expect(c.props.class).toBe('state-mark state-mark--pending state-mark--chip')
    expect(text(c)).toBe('3 waiting')
    expect([c.props['data-to-sign'], c.props['data-waiting']]).toEqual([2, 1])
  })

  it('A and B: said apart, in amber where something waits for you; the pending chip where only the others’ wait', () => {
    const both = count({ split: true, toSign: 2, waiting: 1 })
    expect(both.props.class).toBe('state-mark state-mark--chip pending-block__sign')
    expect(text(both)).toBe('2 to sign · 1 waiting')
    expect(text(count({ split: true, toSign: 2, waiting: 0 }))).toBe('2 to sign')
    const others = count({ split: true, toSign: 0, waiting: 1 })
    expect(others.props.class).toBe('state-mark state-mark--pending state-mark--chip')
    expect(text(others)).toBe('1 waiting')
    // the glyph before the words, as the pending chip's
    expect((kids(both)[0] as Node).props.class).toBe('state-mark__glyph')
  })

  it('the design copy: the amber chip’s words in the text amber, its rule in the badge’s amber; Home’s badge only where the place shows it', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const at = css.indexOf('\n.pending-block__line .pending-block__sign {')
    expect(at).toBeGreaterThan(-1)
    const rule = css.slice(at, css.indexOf('}', at))
    expect(rule).toContain('color: var(--text-amber);')
    expect(rule).toContain('border-color: var(--state-amber);')
    const home = readFileSync(new URL('../src/screens/safe-home.tsx', import.meta.url), 'utf8')
    expect(home).toContain('mark={show.badge && toSign > 0 && <WaitMark n={toSign} />}')
    expect(home).toContain("{pending > 0 && <PendingCount split={show.split} chips={look === 'chips'} {...counts} />}")
  })
})

describe('the play states', () => {
  const OPTIONS: [string, WaitPlace][] = [
    ['a', 'history'],
    ['b', 'waiting'],
  ]

  it('for A and B: Home, the list Review opens and Activity on the team Safe, and Home with nothing waiting', () => {
    for (const [o] of OPTIONS) {
      const route = (s: string) => STATES.find((x) => x.id === `pending-${o}-${s}`)?.route
      expect([route('home'), route('review'), route('activity'), route('none')]).toEqual(['/', `/safe/${CHAIN}/${SAFE}/waiting`, `/safe/${CHAIN}/${SAFE}/activity`, '/'])
    }
  })

  for (const [o, place] of OPTIONS)
    it(`${o.toUpperCase()}: 2 to sign and 1 waiting; Activity shows ${place === 'history' ? 'To sign alone, the two transfers, the site’s call off it' : 'Waiting alone, the site’s call'}`, async () => {
      for (const s of ['home', 'review', 'activity']) {
        const st = await seeded(`pending-${o}-${s}`)
        expect(await waitPlace(st.db), s).toBe(place)
        expect(await homeCounts(st), s).toEqual({ toSign: 2, waiting: 1, pending: 3 })
        // Home's block and its words, and no badge on its Activity
        expect(showWaiting(3, false)).toBe(true)
        expect(text(count({ split: waitShown(place).split, toSign: 2, waiting: 1 }))).toBe('2 to sign · 1 waiting')
        expect(waitShown(place).badge).toBe(false)
        // Activity's groups, as it reads the queue (today's groups, for comparison)
        const read = await readPendingOn(st.env, st.dev, CHAIN, SAFE)
        if ('failed' in read) throw new Error('the queue didn’t answer')
        const shown = pendingShown([read], place)
        expect(shown.toSign.map((r) => [r.kind, r.signed, r.of, r.chain])).toEqual(
          place === 'history'
            ? [
                ['sent', 1, 2, CHAIN],
                ['sent', 1, 2, CHAIN],
              ]
            : [],
        )
        expect(shown.waiting.map((r) => [r.kind, r.signed, r.of, r.chain])).toEqual(place === 'waiting' ? [['call', 1, 2, CHAIN]] : [])
        expect(pendingShown([read], 'groups').toSign.map((r) => [r.kind, r.signed])).toEqual([
          ['sent', 1],
          ['sent', 1],
        ])
        // History, the same in either
        const h = await readActivity(st.db, CHAIN, SAFE)
        expect(h.status === 'ok' && h.entries.length).toBe(6)
      }
    })

  for (const [o, place] of OPTIONS)
    it(`${o.toUpperCase()}, nothing waiting: no block on Home, History alone on Activity`, async () => {
      const st = await seeded(`pending-${o}-none`)
      expect(await waitPlace(st.db)).toBe(place)
      expect(await homeCounts(st)).toEqual({ toSign: 0, waiting: 0, pending: 0 })
      expect(showWaiting(0, false)).toBe(false)
      const read = await readPendingOn(st.env, st.dev, CHAIN, SAFE)
      expect(read).toEqual({ chain: CHAIN, toSign: [], waiting: [] })
      const h = await readActivity(st.db, CHAIN, SAFE)
      expect(h.status === 'ok' && h.entries.length).toBe(6)
    })
})

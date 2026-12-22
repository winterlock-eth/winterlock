// The play page's options for the Safe's screens (play/states-safe-tries.ts, play/safe-tries.tsx):
// the wallet fills none of their places (src/tries.ts), each state fills its own, the exposure is
// never said to be protected unless the check found it so, and the guide's numbers are the Safe's.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync, readdirSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { beforeAfter } from '../src/play/safe-tries'
import { STATES } from '../src/play/states'
import { JOIN_FIND, REGULAR_FIVE_SAFE } from '../src/play/states-join'
import { SAFE_TRY_STATES } from '../src/play/states-safe-tries'
import { CHAIN, OWNER, PROPOSER, SAFE, network, standIns } from '../src/play/world'
import { checkRoute } from '../src/screens/check'
import { joinGuideRoute } from '../src/screens/join'
import { type GuideFacts, guideNumbers } from '../src/screens/join-guide'
import { type Tries, TRIES } from '../src/tries'
import { MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
  for (const k of Object.keys(TRIES) as (keyof Tries)[]) delete TRIES[k]
  JOIN_FIND.as = null
})

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)

describe('the places for a try', () => {
  it('are empty in the wallet, and only the play page fills them or draws in them', () => {
    expect(TRIES).toEqual({})
    const src = new URL('../src/', import.meta.url)
    const files = (readdirSync(src, { recursive: true }) as string[]).filter((f) => /\.tsx?$/.test(f) && !f.startsWith('play/') && f !== 'tries.ts')
    for (const f of files) {
      const text = readFileSync(new URL(f, src), 'utf8')
      expect(text, f).not.toMatch(/\bTRIES(\.\w+)?\s*=[^=]|assign\(TRIES|safe-tries/)
    }
  })

  it('each state is in the catalog once, has a label of its own, and an option fills one place at least', async () => {
    expect(new Set(SAFE_TRY_STATES.map((s) => s.label)).size).toBe(SAFE_TRY_STATES.length)
    for (const s of SAFE_TRY_STATES) {
      expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
      const w = standIns()
      network(w)
      await s.seed!(await openDb(new IDBFactory()), w)
      expect(Object.keys(TRIES).length > 0, s.id).toBe(s.id.startsWith('try-'))
      for (const k of Object.keys(TRIES) as (keyof Tries)[]) delete TRIES[k]
    }
  }, 60_000)
})

describe('a watched Safe’s exposure', () => {
  const show = async (id: string) => {
    const s = SAFE_TRY_STATES.find((x) => x.id === id)!
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await s.seed!(db, w)
    await act(() => render(null, root as never))
    const at = id.includes('balance') ? 'poster' : 'block'
    const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} } as AppState
    await act(() => render(h(AppContext.Provider, { value: app }, h('div', null, TRIES.exposure!(at, { chain: CHAIN, safe: REGULAR_FIVE_SAFE }))), root as never))
    const end = id.endsWith('checking') ? 'reading' : null
    for (let i = 0; i < 200 && !end && q('try-exposure')!.getAttribute('data-state') === 'reading'; i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    const el = q('try-exposure')!
    const link = el.tagName === 'A' ? el : el.querySelector('a')
    return { state: el.getAttribute('data-state'), text: el.textContent, href: link?.getAttribute('href') ?? null }
  }

  for (const look of ['row', 'card', 'balance'])
    it(`${look}: checked by itself; the guide only where it is exposed; protected only where the check says so`, async () => {
      const exposed = await show(`try-exposure-${look}-exposed`)
      expect([exposed.state, exposed.href]).toEqual(['danger', `#${joinGuideRoute(CHAIN, REGULAR_FIVE_SAFE)}`])
      expect(exposed.text).toContain('Not protected yet')
      const safe = await show(`try-exposure-${look}-protected`)
      expect([safe.state, safe.href]).toEqual(['protected', `#${checkRoute(CHAIN, REGULAR_FIVE_SAFE)}`])
      for (const [id, state] of [
        ['unknown', 'unknown'],
        ['checking', 'reading'],
        ['failed', 'failed'],
      ]) {
        const x = await show(`try-exposure-${look}-${id}`)
        expect(x.state, id).toBe(state)
        expect(x.text, id).not.toMatch(/rotected|must sign$/)
        expect(x.href, id).toBe(id === 'unknown' ? `#${checkRoute(CHAIN, REGULAR_FIVE_SAFE)}` : null)
      }
    })
})

describe('the guide’s before and after', () => {
  const facts = (o: Partial<GuideFacts>): GuideFacts => ({ chain: CHAIN, safe: SAFE, threshold: 3, signers: 5, added: false, old: Array(5).fill(PROPOSER.address), replaced: false, modules: 0, watching: true, ...o })
  const of = (path: 'add' | 'raise' | 'rotate', f: GuideFacts) => beforeAfter(path, f, guideNumbers(f))

  it('are the Safe’s own numbers: threshold, signers, old signers', () => {
    const f = facts({})
    expect(of('rotate', f)).toEqual([[3, 5, 5], [3, 5, 2]])
    expect(of('add', f)).toEqual([[3, 5, 5], [3, 6, 5]])
    expect(of('raise', f)).toEqual([[3, 5, 5], [6, 6, 5]])
    const one = facts({ threshold: 1, signers: 1, old: [PROPOSER.address] })
    expect([of('rotate', one), of('add', one), of('raise', one)]).toEqual([[[1, 1, 1], [1, 1, 0]], [[1, 1, 1], [1, 2, 1]], [[1, 1, 1], [2, 2, 1]]])
    // yours in already: nothing to add
    expect(of('add', facts({ added: true, signers: 6 }))).toBeNull()
  })
})

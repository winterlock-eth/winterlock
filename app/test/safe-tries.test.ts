// The play page's options for the Safe's screens (play/states-safe-tries.ts, play/safe-tries.tsx):
// the wallet fills none of their places (src/tries.ts), each try fills its own; and on a Safe only
// watched, Send leads into no payment.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync, readdirSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { JOIN_FIND } from '../src/play/states-join'
import { SAFE_TRY_STATES } from '../src/play/states-safe-tries'
import { OWNER, network, standIns } from '../src/play/world'
import { AskTeam, SignKey } from '../src/screens/ask-team'
import { type Tries, TRIES } from '../src/tries'
import { MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
  vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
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

describe('a Safe only watched', () => {
  it('“Ask your team to add you” holds the signer’s address to copy and Done, nothing that leads into a payment (Home opens it: home-reads.test.ts)', async () => {
    let closed = 0
    await act(() => render(h(AskTeam, { open: true, onClose: () => closed++, signer: OWNER, under: h('p', null, 'Home') }), root as never))
    const over = q('ask-team')!
    expect(over.textContent).toContain('You only watch this Safe, so you can’t send from it.')
    expect(over.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    // the copy icon and Done, nothing that leads on
    expect(over.querySelectorAll('button').map((b) => b.getAttribute('data-testid'))).toEqual(['signer-copy-icon', 'ask-team-done'])
    expect(over.querySelectorAll('a')).toEqual([])
    await act(() => q('ask-team-done')!.click())
    expect(closed).toBe(1)
  })

  it('the key: crossed out and named “View only”; amber only beside “You can sign”', async () => {
    await act(() => render(h('div', null, h(SignKey, { signs: false }), h(SignKey, { signs: true })), root as never))
    const [watching, signs] = doc.querySelectorAll('[data-testid="sign-key"]')
    expect([watching.getAttribute('class'), watching.textContent, watching.querySelector('use')!.getAttribute('href')]).toEqual(['sign-key', 'View only', expect.stringContaining('#signer-not-here')])
    expect([signs.getAttribute('class'), signs.textContent, signs.querySelector('use')!.getAttribute('href')]).toEqual(['sign-key sign-key--signs', 'You can sign', expect.stringContaining('#signer-here')])
  })
})

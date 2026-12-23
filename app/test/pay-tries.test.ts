// The play page's options for how a payment's screens move (src/pay-tries.ts, screens/pay-motion.ts,
// play/states-pay-tries.ts): the wallet sets none; the strip that goes
// stays, inert, only as long as its motion, and not at all with reduced motion; a review that leaves
// without a payment leaves nothing behind. Nothing is laid out here: the motion itself is looked at.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync, readdirSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { PAYMENT_SAVED } from '../src/lib/flat-owner'
import { submit, submitClock, submitSeen, submitStrip } from '../src/lib/submit-strip'
import { PAY_TRIES, type PayTries } from '../src/pay-tries'
import { STATES } from '../src/play/states'
import { PAY_TRY_STATES } from '../src/play/states-pay-tries'
import { CHAIN, WALLET, network, standIns } from '../src/play/world'
import { reviewLeaves, sheetLeaves } from '../src/screens/pay-motion'
import { SubmitStrip } from '../src/screens/submit-strip'
import { MiniDocument, type MiniElement } from './mini-dom'

const clear = () => (Object.keys(PAY_TRIES) as (keyof PayTries)[]).forEach((k) => delete PAY_TRIES[k])

describe('the options', () => {
  afterEach(() => {
    clear()
    vi.unstubAllGlobals()
  })

  it('are unset in the wallet, and only the play page sets one', () => {
    expect(PAY_TRIES).toEqual({})
    const src = new URL('../src/', import.meta.url)
    for (const f of (readdirSync(src, { recursive: true }) as string[]).filter((f) => /\.tsx?$/.test(f) && !f.startsWith('play/') && f !== 'pay-tries.ts'))
      expect(readFileSync(new URL(f, src), 'utf8'), f).not.toMatch(/PAY_TRIES(\.\w+)?\s*=[^=]|assign\(PAY_TRIES/)
  })

  it('each state is in the catalog once with a label of its own; the picked ways set no option, the others one', async () => {
    expect(new Set(PAY_TRY_STATES.map((s) => s.label)).size).toBe(PAY_TRY_STATES.length)
    for (const s of PAY_TRY_STATES) {
      expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
      const w = standIns()
      network(w)
      await s.seed!(await openDb(new IDBFactory()), w)
      expect(Object.keys(PAY_TRIES).length > 0, s.id).toBe(s.id.startsWith('try-'))
      clear()
    }
  })
})

describe('the strip and what leaves', () => {
  let doc: MiniDocument
  let root: MiniElement
  let reduced: boolean
  let finish: () => void
  const strip = () => doc.querySelector('[data-testid="submit-strip"]')!
  const row = () => doc.querySelector('[data-testid="submit-strip-row"]')
  const flush = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))

  beforeEach(async () => {
    doc = new MiniDocument()
    reduced = false
    vi.stubGlobal('document', doc)
    vi.stubGlobal('matchMedia', () => ({ matches: reduced }))
    root = doc.body.appendChild(doc.createElement('div'))
    await act(() => render(h(SubmitStrip, {}), root as never))
    const finished = new Promise<void>((r) => (finish = r))
    Object.assign(strip(), { getAnimations: () => [{ finished }] })
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    clear()
    vi.unstubAllGlobals()
  })

  /** A payment saved and delivered, then a read that finds nothing pending: the strip's end. */
  async function comeAndGo(kind: 'sending' | 'cancelling' = 'sending') {
    let deliver!: () => void
    const out = submit(kind, CHAIN, WALLET, async (step) => {
      step(PAYMENT_SAVED)
      await new Promise<void>((r) => (deliver = r))
    })
    await flush()
    expect(row()).not.toBeNull()
    const came = strip().getAttribute('data-go')
    deliver()
    await out.done
    submitSeen(false, submitClock())
    await flush()
    expect(submitStrip()).toBeNull()
    return came
  }

  it('is there at once under a review that folds into it; its row stays while it goes, then is gone', async () => {
    expect(await comeAndGo()).toBeNull()
    expect(strip().getAttribute('data-go')).toBe('out')
    expect(row()).not.toBeNull()
    finish()
    await flush()
    expect(row()).toBeNull()
    expect(strip().getAttribute('data-go')).toBeNull()
  })

  it('comes in by itself where no review folds into it: a cancellation, or another way from the review', async () => {
    expect(await comeAndGo('cancelling')).toBe('in')
    finish()
    await flush()
    PAY_TRIES.sheet = 'rise'
    expect(await comeAndGo()).toBe('in')
  })

  it('with reduced motion nothing moves', async () => {
    reduced = true
    expect(await comeAndGo()).toBeNull()
    expect(row()).toBeNull()
    const before = doc.body.childNodes.length
    reviewLeaves(root as never)
    sheetLeaves(root as never, undefined)
    expect(doc.body.childNodes.length).toBe(before)
  })
})

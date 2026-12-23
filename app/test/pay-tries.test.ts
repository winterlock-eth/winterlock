// How a payment's screens move (screens/pay-motion.ts, play/states-pay-tries.ts): the strip that goes
// stays, inert, only as long as its motion, and not at all with reduced motion; a review that leaves
// without a payment leaves nothing behind. Nothing is laid out here: the motion itself is looked at.

import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { PAYMENT_SAVED } from '../src/lib/flat-owner'
import { submit, submitClock, submitSeen, submitStrip } from '../src/lib/submit-strip'
import { STATES } from '../src/play/states'
import { PAY_TRY_STATES } from '../src/play/states-pay-tries'
import { CHAIN, WALLET } from '../src/play/world'
import { reviewLeaves, sheetLeaves } from '../src/screens/pay-motion'
import { SubmitStrip } from '../src/screens/submit-strip'
import { MiniDocument, type MiniElement } from './mini-dom'

describe('the states', () => {
  it('each is in the catalog once with a label of its own', () => {
    expect(new Set(PAY_TRY_STATES.map((s) => s.label)).size).toBe(PAY_TRY_STATES.length)
    for (const s of PAY_TRY_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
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

  it('comes in by itself where no review folds into it: a cancellation', async () => {
    expect(await comeAndGo('cancelling')).toBe('in')
  })

  it('with reduced motion nothing moves', async () => {
    reduced = true
    expect(await comeAndGo()).toBeNull()
    expect(row()).toBeNull()
    const before = doc.body.childNodes.length
    reviewLeaves(root as never)
    sheetLeaves(root as never)
    expect(doc.body.childNodes.length).toBe(before)
  })
})

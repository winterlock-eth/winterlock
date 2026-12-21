// Loading placeholders (design/components.css, 59; Max's pick of 21 Dec, Option A and the zero-jump
// construct): while Home's values are read, each slot holds its place with a placeholder inside the
// real component's element, the poster busy and "Reading…" said once; once read, the content in
// the same elements and no placeholder left. Home is rendered into a page (test/mini-dom.ts) over
// the play page's stand-ins (src/play/world.ts), its chain held back to keep it reading.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { parseEther } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext } from '../src/app'
import { openDb } from '../src/lib/db'
import { forgetKnown, knownKey, lastKnown } from '../src/lib/last-known'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, OWNER, SAFE, WAITING, type World, network, standIns } from '../src/play/world'
import { type OwnWaiting, OwnWaitingContext, SafeScreen } from '../src/screens/safe-home'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/', href: 'http://localhost/', origin: 'http://localhost' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  forgetKnown()
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

/** Lets the screen's reads come back, and renders what they set. */
const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const $ = (selector: string) => doc.querySelector(selector)
const $$ = (selector: string) => doc.querySelectorAll(selector)

/** The play page's Home state (the team Safe, its two transfers waiting), its stand-ins reached. */
async function seeded(): Promise<{ w: World; db: IDBDatabase }> {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === 'home')!.seed!(db, w)
  return { w, db }
}

/** The chain's answers held back until `open` is called. */
function holdChain(w: World) {
  let open!: () => void
  const gate = new Promise<void>((r) => (open = r))
  const undo = w.chain.intercept(() => gate.then(() => undefined))
  return () => {
    undo()
    open()
  }
}

/** Home of `safe` on the play page's chain, what waits outside its queue `own`. */
async function home(db: IDBDatabase, w: World, safe = SAFE, own: OwnWaiting[] = []) {
  const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
  await act(() => render(h(AppContext.Provider, { value: app as never }, h(OwnWaitingContext.Provider, { value: async () => own }, h(SafeScreen, { key: safe, chain: CHAIN, safe }))), root as never))
}

/** Settles until `selector` shows, as the screen's reads come back. */
async function until(selector: string) {
  for (let i = 0; i < 200 && !$(selector); i++) await settle()
  expect($(selector), selector).not.toBeNull()
}

describe('Home while it is read', () => {
  it('every slot holds a placeholder inside its own element: the figure, its line, the band, the actions, the tokens', async () => {
    const { w, db } = await seeded()
    const open = holdChain(w)
    try {
      await home(db, w)
      for (let i = 0; i < 5; i++) await settle()
      const poster = $('section.poster')!
      expect(poster.getAttribute('aria-busy')).toBe('true')
      // a test network: the amount and its unit, no "$"; its line's words known from the first frame
      const figure = $('[data-testid="figure-reading"]')!
      expect(figure.getAttribute('class')).toBe('poster__figure poster__figure--loading')
      expect(figure.getAttribute('aria-hidden')).toBe('true')
      expect(figure.querySelectorAll('.placeholder').map((p) => p.getAttribute('class'))).toEqual(['placeholder', 'placeholder placeholder--muted poster__unit'])
      expect($('[data-testid="no-price"]')!.textContent).toBe('Test tokens have no price.')
      expect($('[data-testid="poster-status"]')!.getAttribute('role')).toBe('status')
      expect($('[data-testid="poster-status"]')!.textContent).toBe('Reading…')
      expect($('[data-testid="poster-status"]')!.getAttribute('class')).toBe('sr-only')
      // the band flat at its height, crossed by the light
      const band = $('[data-testid="horizon"]')!
      expect(band.getAttribute('class')).toBe('horizon stratum--bleed horizon--loading')
      expect(band.getAttribute('aria-hidden')).toBe('true')
      // the real actions, aria-disabled until the account is read
      for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBe('true')
      // three token rows, a token row's own markup, a placeholder in each slot, no link
      const rows = $$('[data-testid="tokens-reading"] li')
      expect(rows).toHaveLength(3)
      expect($('[data-testid="tokens-reading"]')!.getAttribute('aria-hidden')).toBe('true')
      const slot = (c: string) => rows[0].querySelector(`.${c} .placeholder`)?.getAttribute('class')
      expect(['token-row__art', 'list-row__title', 'list-row__meta', 'token-row__amount', 'token-row__value'].map(slot)).toEqual([
        'placeholder placeholder--disc',
        'placeholder',
        'placeholder placeholder--muted',
        'placeholder',
        'placeholder placeholder--muted',
      ])
      expect($('[data-testid="tokens-reading"] a')).toBeNull()
      expect($('[data-testid="token-row"]')).toBeNull()
      // nothing known to wait: no block until the queue says so
      expect($('[data-testid="pending-block"]')).toBeNull()
    } finally {
      open()
    }
  })

  it('what waits, where the screen knows it: the heading and Review in words, the count a placeholder chip', async () => {
    const { w, db } = await seeded()
    const open = holdChain(w)
    try {
      const own: OwnWaiting = { chain: CHAIN, safe: SAFE, nonce: 3n, d: { kind: 'eth', to: WAITING.to, value: parseEther('0.25') }, href: '#' }
      await home(db, w, SAFE, [own])
      for (let i = 0; i < 5; i++) await settle()
      const block = $('[data-testid="pending-block"]')!
      expect(block.querySelector('.pending-block__head')!.textContent).toBe('Pending transactions')
      expect(block.querySelector('.pending-block__review')!.textContent).toBe('Review')
      const chip = block.querySelector('[data-testid="pending-reading"]')!
      expect(chip.getAttribute('class')).toBe('state-mark state-mark--chip state-mark--placeholder')
      expect(chip.getAttribute('aria-hidden')).toBe('true')
      expect(chip.querySelectorAll('.placeholder').map((p) => p.getAttribute('class'))).toEqual(['placeholder placeholder--glyph state-mark__glyph', 'placeholder'])
      expect(block.querySelector('[data-testid="pending-count"]')).toBeNull()
    } finally {
      open()
    }
  })

  it('once read: the content in the same elements, no placeholder, nothing busy or disabled', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="balance-figure"]')
    await until('[data-testid="pending-count"]')
    await until('[data-testid="token-row"]')
    expect($$('.placeholder').map((p) => `${p.parentElement?.getAttribute('class')} ${p.parentElement?.getAttribute('data-testid')}`)).toEqual([])
    expect($('section.poster')!.getAttribute('aria-busy')).toBeNull()
    expect($('[data-testid="poster-status"]')).toBeNull()
    expect($('[data-testid="figure-reading"]')).toBeNull()
    expect($('[data-testid="horizon"]')!.getAttribute('class')).toBe('horizon stratum--bleed')
    for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBeNull()
    expect($('[data-testid="tokens-reading"]')).toBeNull()
    expect($$('[data-testid="token-row"]').length).toBeGreaterThan(0)
    expect($('[data-testid="pending-reading"]')).toBeNull()
  })
})

describe('Home on the way back (stale-while-revalidate)', () => {
  it('shows the last-known values at once, reads them again behind the refresh line, and marks only the figures that changed', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="pending-count"]')
    await until('[data-testid="held-usdc"]')
    const figure = () => $('[data-testid="balance-figure"]')!.textContent
    const before = figure()
    const usdc = $('[data-testid="held-usdc"]')!.textContent
    expect($$('[data-testid="mark-updated"]')).toEqual([])
    // away from Home (Send, Activity, a token, Settings), the Safe's ETH changing meanwhile
    await act(() => render(null, root as never))
    w.chain.setBalance(SAFE, parseEther('2'))
    const open = holdChain(w)
    try {
      await home(db, w)
      // its first frame: the values as last read, as content, never a placeholder or "Reading…"
      expect(figure()).toBe(before)
      expect($('[data-testid="held-usdc"]')!.textContent).toBe(usdc)
      expect($$('.placeholder')).toEqual([])
      expect($('[data-testid="poster-status"]')).toBeNull()
      expect($('section.poster')!.getAttribute('aria-busy')).toBeNull()
      expect($('[data-testid="pending-count"]')).not.toBeNull()
      for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBeNull()
      // the refresh line along the horizon's top edge, its first child
      const band = $('[data-testid="horizon"]')!
      const first = band.childNodes[0] as MiniElement
      expect(first.getAttribute('class')).toBe('refresh-line')
      expect(first.getAttribute('aria-hidden')).toBe('true')
      expect($$('[data-testid="mark-updated"]')).toEqual([])
    } finally {
      open()
    }
    for (let i = 0; i < 200 && $('[data-testid="refresh-line"]'); i++) await settle()
    expect($('[data-testid="refresh-line"]')).toBeNull()
    expect(figure()).not.toBe(before)
    expect(figure()).toContain('2')
    // the balance and the ETH row's amount changed and are marked; USDC's didn't and isn't
    expect($('[data-testid="balance-figure"] [data-testid="mark-updated"]')).not.toBeNull()
    expect($('[data-testid="mark-updated"] [data-testid="held-eth"]')).not.toBeNull()
    expect($('[data-testid="mark-updated"] [data-testid="held-usdc"]')).toBeNull()
    expect($('[data-testid="held-usdc"]')!.textContent).toBe(usdc)
  })

  it('never shows another Safe’s, network’s or signer’s values: each its own entry, and a Safe not read yet starts with placeholders', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="held-usdc"]')
    await act(() => render(null, root as never))
    expect(lastKnown(knownKey('home', CHAIN, SAFE, OWNER))).toBeDefined()
    expect(lastKnown(knownKey('home', CHAIN, SAFE.toLowerCase(), OWNER.toLowerCase()))).toBeDefined()
    expect(lastKnown(knownKey('home', CHAIN, ALL_SIGN_SAFE, OWNER))).toBeUndefined()
    expect(lastKnown(knownKey('home', 42161, SAFE, OWNER))).toBeUndefined()
    expect(lastKnown(knownKey('home', CHAIN, SAFE, ALL_SIGN_SAFE))).toBeUndefined()
    const open = holdChain(w)
    try {
      await home(db, w, ALL_SIGN_SAFE)
      expect($('[data-testid="figure-reading"]')).not.toBeNull()
      expect($('[data-testid="balance-figure"]')).toBeNull()
      expect($('[data-testid="tokens-reading"]')).not.toBeNull()
      expect($('[data-testid="refresh-line"]')).toBeNull()
    } finally {
      open()
    }
  })
})

describe('in the design copy (components.css, 59)', () => {
  it('with reduced motion no light on the blocks or the band, and the refresh line still, lit along its length', () => {
    const at = css.indexOf('\n   59. ')
    const section = css.slice(at, css.indexOf('\n   60. ', at))
    const reduced = section.slice(section.indexOf('@media (prefers-reduced-motion: reduce) {'))
    expect(reduced).toMatch(/\.placeholder::after,\s+\.horizon--loading \.horizon__sky::after \{\s+content: none;/)
    expect(reduced).toMatch(/\.refresh-line::after \{\s+width: 100%;\s+transform: none;\s+animation: none;/)
  })
})

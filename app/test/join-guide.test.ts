// Add a Safe's two ways in and the protection guide modal (screens/join.tsx, screens/join-guide.tsx,
// design/components.css 65): 1 of 1, 3 of 5, signer already in, only watching, a module, no Safe
// app on the network, wrong choice for the Safe (both ways), closing on every view (Later and
// Escape), keyboard focus handling, wording rules, and design tokens.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { h, render } from 'preact'
import { useState } from 'preact/hooks'
import { act } from 'preact/test-utils'
import { getAddress, isAddressEqual } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { joinedSafes } from '../src/lib/safe-list'
import { page } from '../src/play/catalog'
import { STATES } from '../src/play/states'
import { JOIN_SAMPLE, MODULE, REGULAR_FIVE_SAFE, REGULAR_ONE_SAFE } from '../src/play/states-join'
import { CHAIN, FOURTH_OWNER, NOT_LISTED, OWNER, PROPOSER, SAFE, THIRD_OWNER, type World, network, standIns } from '../src/play/world'
import { JOIN_TEXTS, type JoinPort, JoinPage, joinChoiceRoute, joinGuideRoute, joinRoute } from '../src/screens/join'
import { GUIDE_TEXTS, type GuideFacts, type GuidePath, type GuideView, ProtectGuide, guideLinks, guideNumbers } from '../src/screens/join-guide'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
let w: World
const place = { hash: '' }
const past = new Set<string>()
let asked: { url: string; method: string }[]

beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', place)
  vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
  vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
  place.hash = ''
  root = doc.body.appendChild(doc.createElement('div'))
})

afterEach(async () => {
  await act(() => render(null, root as never))
  if (w) past.add(w.chain.rpcUrl)
  vi.unstubAllGlobals()
})

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const words = (id: string) => q(id)?.textContent.replace(/\s+/g, ' ').trim()
const under = () => doc.querySelector('.ready-under')!
const escapeKey = () => act(() => void (doc.activeElement ?? doc.body).dispatchEvent(new DomEvent('keydown', { bubbles: true, key: 'Escape' })))

async function until(done: () => unknown) {
  for (let i = 0; i < 300 && !done(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  expect(done(), 'shown').toBeTruthy()
}

async function seeded(id: string): Promise<AppState> {
  w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed!(db, w)
  const answer = globalThis.fetch
  asked = []
  w.chain.asked.length = 0
  vi.stubGlobal('fetch', async (url: string, init?: RequestInit) => {
    if (![...past].some((p) => String(url).startsWith(p))) asked.push({ url: String(url), method: init?.method ?? 'GET' })
    return answer(url, init)
  })
  return { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} } as AppState
}

async function openState(id: string, shown: string, port?: JoinPort) {
  const app = await seeded(id)
  const { route } = STATES.find((s) => s.id === id)!
  place.hash = `#${route}`
  const screen = port ? h(JoinPage, { p: route.split('/').filter(Boolean), owner: OWNER, port }) : page(route, { owner: OWNER })
  await act(() => render(h(AppContext.Provider, { value: app }, screen), root as never))
  await until(() => q(shown))
  return app
}

/** Verifies the chain was only read (no signing or sending) and nothing hit the relayer. */
function onlyRead() {
  expect([...new Set(w.chain.asked.map((a) => a.method))].filter((m) => !/^eth_(call|getCode|getStorageAt|getTransactionCount|getBalance|chainId|blockNumber|getBlockByNumber)$/.test(m))).toEqual([])
  expect(asked.filter((a) => a.url.startsWith(w.relayer.url))).toEqual([])
}

/** Renders ProtectGuide directly over a minimal underlying screen with a focusable control. */
async function renderGuide(facts: GuideFacts, opts: { initialView?: GuideView; onClose?: () => void } = {}) {
  let closed = 0
  const underScreen = h('main', { 'data-testid': 'under' }, h('button', { type: 'button', 'data-testid': 'under-btn' }, 'Open the Safe'))
  let setOpenExternal!: (v: boolean) => void
  function StatefulHost() {
    const [open, setOpen] = useState(true)
    setOpenExternal = setOpen
    return h(ProtectGuide, {
      open,
      onClose: () => {
        closed++
        setOpen(false)
        opts.onClose?.()
      },
      facts,
      owner: OWNER,
      initialView: opts.initialView,
      under: underScreen,
    })
  }
  await act(() => render(h(StatefulHost, null), root as never))
  return { get closed() { return closed }, reopen: () => act(() => setOpenExternal(true)) }
}

const ONE_OF_ONE: GuideFacts = {
  chain: CHAIN,
  safe: REGULAR_ONE_SAFE,
  threshold: 1,
  signers: 1,
  added: false,
  old: [PROPOSER.address],
  replaced: false,
  modules: 0,
  watching: true,
}

const THREE_OF_FIVE: GuideFacts = {
  chain: CHAIN,
  safe: REGULAR_FIVE_SAFE,
  threshold: 3,
  signers: 5,
  added: false,
  old: [
    PROPOSER.address,
    THIRD_OWNER,
    FOURTH_OWNER,
    getAddress('0x0000000000000000000000000000000000000005'),
    getAddress('0x0000000000000000000000000000000000000006'),
  ],
  replaced: false,
  modules: 0,
  watching: true,
}

const SIGNER_ALREADY_IN: GuideFacts = {
  chain: CHAIN,
  safe: SAFE,
  threshold: 2,
  signers: 3,
  added: true,
  old: [PROPOSER.address, THIRD_OWNER],
  replaced: false,
  modules: 0,
  watching: false,
}

describe('the protection guide: 1 of 1 regular Safe (all three paths, step by step)', () => {
  it('opens on the chooser with one status sentence, three choices, Rotate recommended, and Later', async () => {
    await renderGuide(ONE_OF_ONE)
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
    expect(under().inert).toBe(true)
    expect(words('guide-status')).toBe('This Safe is 1 of 1, and its signer isn’t designed to resist quantum computers.')
    expect(q('guide-add-done')).toBeNull()
    expect(q('guide-module')).toBeNull()
    expect(words('guide-recommended')).toBe('Recommended')
    expect(words('guide-path-add')).toContain('Add a key')
    expect(words('guide-path-raise')).toContain('Add a key and raise the threshold')
    expect(words('guide-path-rotate')).toContain('Rotate a signer')
    expect(words('guide-later')).toBe('Later')
  })

  it('Add a key: 1 of 1 becomes 1 of 2, doesn’t protect yet, way to try first; Step 2 shows address + Copy; Step 3 has both links', async () => {
    await renderGuide(ONE_OF_ONE)
    await act(() => q('guide-path-add')!.click())
    expect(words('guide-step-count')).toBe('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('1 of 2')
    expect(words('guide-copy-text')).toContain('1 of 1 to 1 of 2')
    expect(words('guide-copy-text')).toContain('doesn’t protect it')
    expect(words('guide-copy-text')).toContain('try your new signer first')

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 3 of 3')
    expect(q('guide-next')).toBeNull()
    const exp = q('guide-link-exposure')!
    const appLink = q('guide-link-safe-app')!
    expect(exp.getAttribute('href')).toBe(`https://winterlock.eth.limo/check/#/sep:${REGULAR_ONE_SAFE}`)
    expect(exp.getAttribute('target')).toBe('_blank')
    expect(exp.getAttribute('rel')).toBe('noopener noreferrer')
    expect(appLink.getAttribute('href')).toBe(`https://app.safe.global/settings/setup?safe=sep:${REGULAR_ONE_SAFE}`)
    expect(appLink.getAttribute('target')).toBe('_blank')
    expect(appLink.getAttribute('rel')).toBe('noopener noreferrer')

    // Back walks step 3 -> 2 -> 1 -> chooser
    await act(() => q('guide-back')!.click())
    expect(words('guide-step-count')).toBe('Step 2 of 3')
    await act(() => q('guide-back')!.click())
    expect(words('guide-step-count')).toBe('Step 1 of 3')
    await act(() => q('guide-back')!.click())
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
  })

  it('Add a key and raise the threshold: 1 of 1 becomes 2 of 2, explains higher than old signers and lock-out risk', async () => {
    await renderGuide(ONE_OF_ONE)
    await act(() => q('guide-path-raise')!.click())
    expect(words('guide-step-count')).toBe('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('2 of 2')
    expect(words('guide-copy-text')).toContain('1 of 1 to 2 of 2')
    expect(words('guide-copy-text')).toContain('higher than the number of old signers')
    expect(words('guide-risk')).toContain('every signer must sign')
    expect(words('guide-risk')).toContain('losing one key locks the Safe'.replace('losing', 'Losing'))

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(words('guide-copy-text')).toContain('2 of 2')
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 3 of 3')
    expect(q('guide-link-exposure')).not.toBeNull()
    expect(q('guide-link-safe-app')).not.toBeNull()
  })

  it('Rotate a signer (recommended): Winterlock signer takes the old one’s place, 1 of 1 stays 1 of 1', async () => {
    await renderGuide(ONE_OF_ONE)
    await act(() => q('guide-path-rotate')!.click())
    expect(words('guide-step-count')).toBe('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('1 of 1')
    expect(words('guide-copy-text')).toContain('takes the old one’s place')
    expect(words('guide-copy-text')).toContain('1 of 1 stays 1 of 1')

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(q('guide-copy-text')!.querySelector('code')!.getAttribute('title')).toBe(PROPOSER.address)
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()

    await act(() => q('guide-next')!.click())
    expect(words('guide-step-count')).toBe('Step 3 of 3')
    expect(words('guide-copy-text')).toContain('This locks your signers')
    expect(q('guide-link-exposure')).not.toBeNull()
    expect(q('guide-link-safe-app')).not.toBeNull()
  })
})

describe('the protection guide: 3 of 5 regular Safe (real numbers)', () => {
  it('calculates real numbers: 3 of 5 → 3 of 6 (add), 3 of 5 → 6 of 6 (raise), 3 of 5 replacing 3 old signers (rotate)', async () => {
    const g = guideNumbers(THREE_OF_FIVE)
    expect([g.addAfterN, g.raiseTo, g.raiseAfterN, g.allMustSign, g.toReplace, g.oldLeft]).toEqual([6, 6, 6, true, 3, 2])

    await renderGuide(THREE_OF_FIVE)
    expect(words('guide-status')).toBe('This Safe is 3 of 5, and none of its 5 signers is designed to resist quantum computers.')

    await act(() => q('guide-path-add')!.click())
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('3 of 6')
    expect(words('guide-copy-text')).toContain('3 of 5 to 3 of 6')

    await act(() => q('guide-back')!.click())
    await act(() => q('guide-path-raise')!.click())
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('6 of 6')
    expect(words('guide-copy-text')).toContain('3 of 5 to 6 of 6')
    expect(words('guide-copy-text')).toContain('(5)')
    expect(words('guide-risk')).toContain('6 of 6')

    await act(() => q('guide-back')!.click())
    await act(() => q('guide-path-rotate')!.click())
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('3 of 5')
    expect(words('guide-copy-text')).toContain('Replace 3 old signers')
    expect(words('guide-copy-text')).toContain('2 old signers left can’t reach 3')
  })
})

describe('signer already in vs only watching', () => {
  it('marks “Add a key” as Done when your Winterlock signer is already in the Safe', async () => {
    await renderGuide(SIGNER_ALREADY_IN)
    expect(words('guide-status')).toContain('2 of 3')
    expect(words('guide-status')).toContain('already in')
    expect(words('guide-add-done')).toBe('Done')

    // Opening Add a key shows Done and current state
    await act(() => q('guide-path-add')!.click())
    expect(words('guide-add-done')).toBe('Done')
    expect(words('guide-copy-text')).toContain('one of the Safe’s 3 signers')
    expect(words('guide-copy-text')).toContain('can still sign without it')

    // Raise doesn't add a duplicate signer: 2 of 3 -> 3 of 3
    await act(() => q('guide-back')!.click())
    await act(() => q('guide-path-raise')!.click())
    expect(words('guide-example-after')).toContain('3 of 3')
    expect(words('guide-copy-text')).toContain('2 of 3 to 3 of 3')

    // Rotate asks to replace 1 more old signer so fewer than 2 are left
    await act(() => q('guide-back')!.click())
    await act(() => q('guide-path-rotate')!.click())
    expect(words('guide-copy-text')).toContain('Replace 1 old signer')
  })

  it('on DoneScreen of a joined Safe that still isn’t protected, “See how to protect it” opens the guide', async () => {
    await openState('join-done', 'join-guide-open')
    expect(words('join-guide-open')).toBe(JOIN_TEXTS.seeGuide)
    await act(() => q('join-guide-open')!.click())
    expect(q('guide-over')).not.toBeNull()
    expect(words('guide-add-done')).toBe('Done')
    onlyRead()
  })

  it('only watching: regular Safe flow pastes address, checks, adds to watch, and opens the guide over watching DoneScreen', async () => {
    const app = await openState('join-regular-safe', 'join-name')
    expect(q('join-mismatch')).toBeNull()
    expect(words('join-watch')).toBe('Watch this Safe')

    // Name it and watch it -> saved in IndexedDB and navigates to guide
    const nameInput = q('join-name')! as MiniElement & { value: string }
    nameInput.value = 'My Old Safe'
    await act(() => void nameInput.dispatchEvent(new DomEvent('input', { bubbles: true })))
    await act(() => q('join-watch')!.click())
    await until(() => place.hash === joinGuideRoute(CHAIN, REGULAR_ONE_SAFE))

    const saved = await joinedSafes(app.env.db)
    const entry = saved.find((s) => s.chain === CHAIN && isAddressEqual(s.safe, REGULAR_ONE_SAFE))
    expect(entry?.name).toBe('My Old Safe')

    // Render the guide route it navigated to: modal opens immediately over Watching this Safe
    await act(() => render(h(AppContext.Provider, { value: app }, page(joinGuideRoute(CHAIN, REGULAR_ONE_SAFE), { owner: OWNER })), root as never))
    await until(() => q('guide-status'))
    expect(q('guide-over')).not.toBeNull()
    expect(q('guide-add-done')).toBeNull()
    expect(words('join-watching')).toContain('You’re watching this Safe')
    expect(under().inert).toBe(true)

    // Closing reveals Watching this Safe with Open the Safe and See how to protect it
    await act(() => q('guide-later')!.click())
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
    expect(words('join-open')).toBe('Open the Safe')
    expect(words('join-guide-open')).toBe(JOIN_TEXTS.seeGuide)
    onlyRead()
  })
})

describe('a module enabled', () => {
  it('says a module can act without the signers on the chooser and on Step 3 of every path, and lets regular Safes with a module be watched', async () => {
    await openState('join-guide-module', 'guide-module')
    expect(words('guide-module')).toBe('A module can act without the signers.')
    for (const path of ['add', 'raise', 'rotate'] as GuidePath[]) {
      await act(() => q(`guide-path-${path}`)!.click())
      await act(() => q('guide-next')!.click())
      await act(() => q('guide-next')!.click())
      expect(words('guide-module'), path).toBe('A module can act without the signers.')
      await act(() => q('guide-back')!.click())
      await act(() => q('guide-back')!.click())
      await act(() => q('guide-back')!.click())
    }
    onlyRead()

    // Multiple modules wording
    await act(() => render(null, root as never))
    await renderGuide({ ...ONE_OF_ONE, modules: 2 })
    expect(words('guide-module')).toBe('2 modules can act without the signers.')

    // Regular Safe with a module on SafeScreen is NOT refused: can be watched and open the guide
    await act(() => render(null, root as never))
    const app = await seeded('join-regular-safe')
    w.chain.safe(REGULAR_ONE_SAFE).modules = [MODULE]
    const route = joinChoiceRoute('regular', CHAIN, REGULAR_ONE_SAFE)
    await act(() => render(h(AppContext.Provider, { value: app }, page(route, { owner: OWNER })), root as never))
    await until(() => q('join-name'))
    expect(q('join-refused')).toBeNull()
    expect(q('safe-check-modules')).not.toBeNull()
    expect(q('join-watch')!.getAttribute('disabled')).toBeNull()
  })
})

describe('no Safe app on the network (safeApp: null)', () => {
  it('hides “Open this Safe in Safe’s app” and keeps “See this Safe’s exposure” on Arbitrum Sepolia across all three paths', async () => {
    const ARB_SEP = 421614
    const links = guideLinks(ARB_SEP, REGULAR_ONE_SAFE)
    expect(links.exposure).toBe(`https://winterlock.eth.limo/check/#/arb-sep:${REGULAR_ONE_SAFE}`)
    expect(links.safeApp).toBeNull()

    const arbFacts: GuideFacts = { ...ONE_OF_ONE, chain: ARB_SEP }
    for (const path of ['add', 'raise', 'rotate'] as GuidePath[]) {
      await renderGuide(arbFacts, { initialView: { kind: 'step', path, step: 2 } })
      const exp = q('guide-link-exposure')!
      expect(exp, path).not.toBeNull()
      expect(exp.getAttribute('href')).toBe(`https://winterlock.eth.limo/check/#/arb-sep:${REGULAR_ONE_SAFE}`)
      expect(exp.getAttribute('target')).toBe('_blank')
      expect(exp.getAttribute('rel')).toBe('noopener noreferrer')
      expect(q('guide-link-safe-app'), path).toBeNull()
      await act(() => render(null, root as never))
    }
  })
})

describe('wrong choice for the Safe (mismatch handling)', () => {
  it('chose “A regular Safe” but pasted a Safe with your Winterlock signer: says so and continues with test Safe flow', async () => {
    await openState('join-mismatch-regular', 'join-mismatch')
    expect(q('join-mismatch')!.getAttribute('data-mismatch')).toBe('has-yours')
    expect(words('join-mismatch')).toContain('already has your Winterlock signer')
    expect(q('join-step')!.getAttribute('data-flow')).toBe('test')
    expect(q('step-bar')).not.toBeNull()
    expect(words('join-use')).toBe('Add this Safe')
    onlyRead()
  })

  it('chose “A regular Safe” but pasted a Safe with another hash-based signer: says so and continues with Ask / Watch', async () => {
    const app = await seeded('join-regular')
    const route = joinChoiceRoute('regular', CHAIN, NOT_LISTED.teammate)
    await act(() => render(h(AppContext.Provider, { value: app }, page(route, { owner: OWNER })), root as never))
    await until(() => q('join-mismatch'))
    expect(q('join-mismatch')!.getAttribute('data-mismatch')).toBe('has-other')
    expect(words('join-mismatch')).toContain('already has a hash-based signer')
    expect(q('join-ask')).not.toBeNull()
    expect(q('join-watch')).not.toBeNull()
    onlyRead()
  })

  it('chose “A test Safe with Winterlock signers” but pasted a regular Safe: says so and continues with regular watch + guide flow', async () => {
    await openState('join-mismatch-test', 'join-mismatch')
    expect(q('join-mismatch')!.getAttribute('data-mismatch')).toBe('is-regular')
    expect(words('join-mismatch')).toContain('This is a regular Safe')
    expect(q('join-step')!.getAttribute('data-flow')).toBe('regular')
    expect(q('step-bar')).toBeNull()
    expect(words('join-watch')).toBe('Watch this Safe')

    const nameInput = q('join-name')! as MiniElement & { value: string }
    nameInput.value = 'Regular From Test'
    await act(() => void nameInput.dispatchEvent(new DomEvent('input', { bubbles: true })))
    await act(() => q('join-watch')!.click())
    await until(() => place.hash === joinGuideRoute(CHAIN, REGULAR_ONE_SAFE))
    onlyRead()
  })
})

describe('closing the guide on every view (Later and Escape)', () => {
  const views: [string, GuideView][] = [
    ['choose', { kind: 'choose' }],
    ['add-1', { kind: 'step', path: 'add', step: 0 }],
    ['add-2', { kind: 'step', path: 'add', step: 1 }],
    ['add-3', { kind: 'step', path: 'add', step: 2 }],
    ['raise-1', { kind: 'step', path: 'raise', step: 0 }],
    ['raise-2', { kind: 'step', path: 'raise', step: 1 }],
    ['raise-3', { kind: 'step', path: 'raise', step: 2 }],
    ['rotate-1', { kind: 'step', path: 'rotate', step: 0 }],
    ['rotate-2', { kind: 'step', path: 'rotate', step: 1 }],
    ['rotate-3', { kind: 'step', path: 'rotate', step: 2 }],
  ]

  it.each(views)('%s: Later closes the modal, clears inert, and restores focus', async (_name, initialView) => {
    const hdl = await renderGuide(ONE_OF_ONE, { initialView })
    expect(q('guide-over')).not.toBeNull()
    expect(under().inert).toBe(true)
    await act(() => q('guide-later')!.click())
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
    expect(doc.activeElement?.getAttribute('data-testid')).toBe('under-btn')
    expect(hdl.closed).toBe(1)
  })

  it.each(views)('%s: Escape closes the modal, clears inert, and restores focus', async (_name, initialView) => {
    const hdl = await renderGuide(ONE_OF_ONE, { initialView })
    expect(q('guide-over')).not.toBeNull()
    expect(under().inert).toBe(true)
    await escapeKey()
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
    expect(doc.activeElement?.getAttribute('data-testid')).toBe('under-btn')
    expect(hdl.closed).toBe(1)
  })
})

describe('words and design tokens', () => {
  const sampleStrings = (v: unknown): string[] => {
    if (typeof v === 'string') return [v]
    if (typeof v === 'function') {
      const f = v as (...args: unknown[]) => unknown
      const samples = [
        () => f(ONE_OF_ONE, guideNumbers(ONE_OF_ONE)),
        () => f(THREE_OF_FIVE, guideNumbers(THREE_OF_FIVE)),
        () => f(SIGNER_ALREADY_IN, guideNumbers(SIGNER_ALREADY_IN)),
        () => f(guideNumbers(ONE_OF_ONE)),
        () => f(1, 3),
        () => f(2),
      ]
      for (const s of samples) {
        try {
          const r = s()
          if (typeof r === 'string') return [r]
        } catch {
          // try next sample signature
        }
      }
      return []
    }
    if (Array.isArray(v)) return v.flatMap(sampleStrings)
    if (v && typeof v === 'object') return Object.values(v).flatMap(sampleStrings)
    return []
  }

  it('GUIDE_TEXTS and JOIN_TEXTS never say lowercase “safe”, “quantum-proof”, “owner”, “swap”, or “signer key”', () => {
    const all = [...sampleStrings(GUIDE_TEXTS), ...sampleStrings(JOIN_TEXTS)]
    expect(all.length).toBeGreaterThan(20)
    for (const s of all) {
      // Lowercase "safe" (excluding product name "Safe" / "Safe’s")
      expect(s, s).not.toMatch(/\bsafe\b/)
      expect(s, s).not.toMatch(/quantum-proof|quantum-safe/i)
      expect(s, s).not.toMatch(/\bowners?\b|\bswap/i)
      expect(s, s).not.toMatch(/\b(signer key|key signer|signing key)\b/i)
    }
  })

  it('section 65 in design/components.css uses tokens only (no raw hex colours or px values)', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const start = css.lastIndexOf('/* ===', css.lastIndexOf('   65. The Safe protection guide modal'))
    expect(start).toBeGreaterThan(0)
    const own = css.slice(start)
    for (const sel of ['.guide-over__panel', '.guide-over__tag', '.guide-example', '.guide-over__nav']) {
      expect(own, sel).toContain(`\n${sel} {`)
    }
    expect(own.replace(/\/\*[\s\S]*?\*\//g, '')).not.toMatch(/#[0-9a-f]{3,8}\b|\d+px/i)
  })
})

describe('unused exports sanity', () => {
  it('exposes play states in catalog and routes safely', () => {
    expect(JOIN_SAMPLE.chain).toBe(CHAIN)
    expect(joinRoute(CHAIN, SAFE, 'guide')).toBe(joinGuideRoute(CHAIN, SAFE))
  })
})

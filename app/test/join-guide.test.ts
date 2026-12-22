// Add a Safe's real-Safe flow, one-time next-steps modal (ProtectModal) and full-screen protection
// guide steps (GuideStepScreen; screens/join.tsx, screens/join-guide.tsx, design/components.css 65):
// 1 of 1, 3 of 5, signer already in, only watching (Yes -> paths -> full screen; No -> Ask to be
// added), a module, no Safe app on the network, closing on every view (Later and Escape on modal
// and full-screen steps), StepBar at bottom over the sticky button, keyboard focus handling,
// wording rules, and design tokens.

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
import { CHAIN, FOURTH_OWNER, OWNER, PROPOSER, SAFE, THIRD_OWNER, type World, network, standIns } from '../src/play/world'
import { JOIN_TEXTS, type JoinPort, JoinPage, joinGuideRoute, joinRoute } from '../src/screens/join'
import {
  GUIDE_TEXTS,
  type GuideFacts,
  type GuidePath,
  type GuideStepIndex,
  GuideStepScreen,
  type ModalMode,
  ProtectModal,
  guideLinks,
  guideNumbers,
} from '../src/screens/join-guide'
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

/** Renders ProtectModal over a minimal underlying screen with a focusable control. */
async function renderModal(facts: GuideFacts, opts: { initialMode?: ModalMode; onClose?: () => void } = {}) {
  let closed = 0
  let askedToBeAdded = 0
  const chosen: GuidePath[] = []
  const underScreen = h('main', { 'data-testid': 'under' }, h('button', { type: 'button', 'data-testid': 'under-btn' }, 'Open the Safe'))
  function StatefulHost() {
    const [open, setOpen] = useState(true)
    return h(ProtectModal, {
      open,
      onClose: () => {
        closed++
        setOpen(false)
        opts.onClose?.()
      },
      onChoosePath: (p) => {
        chosen.push(p)
        setOpen(false)
      },
      onAskToBeAdded: () => {
        askedToBeAdded++
        setOpen(false)
      },
      facts,
      initialMode: opts.initialMode,
      under: underScreen,
    })
  }
  await act(() => render(h(StatefulHost, null), root as never))
  return {
    get closed() {
      return closed
    },
    get askedToBeAdded() {
      return askedToBeAdded
    },
    chosen,
  }
}

/** Renders a full-screen GuideStepScreen directly. */
async function renderStep(facts: GuideFacts, path: GuidePath, step: GuideStepIndex) {
  let closed = 0
  let opened = 0
  const backRoute = step === 0 ? joinGuideRoute(facts.chain, facts.safe, 'choose') : joinGuideRoute(facts.chain, facts.safe, path, step as 1 | 2)
  const nextRoute = step < 2 ? joinGuideRoute(facts.chain, facts.safe, path, (step + 2) as 2 | 3) : undefined
  await act(() =>
    render(
      h(GuideStepScreen, {
        path,
        step,
        facts,
        owner: OWNER,
        backRoute,
        nextRoute,
        onClose: () => closed++,
        onOpenSafe: () => opened++,
      }),
      root as never,
    ),
  )
  return {
    get closed() {
      return closed
    },
    get opened() {
      return opened
    },
  }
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

describe('the one-time modal and full-screen guide: 1 of 1 Safe (all three paths, step by step)', () => {
  it('opens once asking if you are already a signer; Yes shows the 3 paths; choosing a path closes the modal', async () => {
    const hdl = await renderModal(ONE_OF_ONE)
    expect(q('guide-over')!.getAttribute('data-view')).toBe('ask-signer')
    expect(under().inert).toBe(true)
    expect(words('guide-ask-lead')).toContain('already sign for it with another wallet')
    expect(words('guide-signer-yes')).toContain('Yes, with another wallet')
    expect(words('guide-signer-no')).toContain('No, I’m not a signer')
    expect(words('guide-later')).toBe('Later')

    await act(() => q('guide-signer-yes')!.click())
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
    expect(words('guide-status')).toBe('This Safe is 1 of 1, and its signer isn’t designed to resist quantum computers.')
    expect(q('guide-add-done')).toBeNull()
    expect(q('guide-module')).toBeNull()
    expect(words('guide-recommended')).toBe('Recommended')
    expect(words('guide-path-add')).toContain('Add a key')
    expect(words('guide-path-raise')).toContain('Add a key and raise the threshold')
    expect(words('guide-path-rotate')).toContain('Rotate a signer')

    // Back returns to the signer question
    await act(() => q('guide-back')!.click())
    expect(q('guide-over')!.getAttribute('data-view')).toBe('ask-signer')

    // Choosing a path closes the one-time modal and notifies the parent to open full screen
    await act(() => q('guide-signer-yes')!.click())
    await act(() => q('guide-path-rotate')!.click())
    expect(hdl.chosen).toEqual(['rotate'])
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
  })

  it('clicking “No, I’m not a signer” closes the modal and calls onAskToBeAdded', async () => {
    const hdl = await renderModal(ONE_OF_ONE)
    await act(() => q('guide-signer-no')!.click())
    expect(hdl.askedToBeAdded).toBe(1)
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
  })

  it('Add a key (full screen): Step 1 (1 of 1 to 1 of 2), Step 2 (address + Copy), Step 3 (both links), StepBar over bottom button', async () => {
    await renderStep(ONE_OF_ONE, 'add', 0)
    expect(q('guide-over')).toBeNull()
    expect(q('guide-screen')!.getAttribute('data-path')).toBe('add')
    expect(q('guide-screen')!.getAttribute('data-step')).toBe('1')
    expect(words('step-bar')).toContain('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('1 of 2')
    expect(words('guide-copy-text')).toContain('1 of 1 to 1 of 2')
    expect(words('guide-copy-text')).toContain('doesn’t protect it')
    expect(words('guide-copy-text')).toContain('try your new signer first')
    expect(q('guide-next')!.getAttribute('href')).toBe(`#${joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'add', 2)}`)
    expect(doc.querySelector('.screen-bar__back')!.getAttribute('href')).toBe(`#${joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'choose')}`)

    // StepBar sits at the bottom inside ScreenFoot directly above the bottom-stuck primary button
    const footChildren = q('guide-foot')!.children
    expect(footChildren[0].getAttribute('data-testid')).toBe('step-bar')
    expect(footChildren[1].getAttribute('data-testid')).toBe('guide-next')
    expect(footChildren[2].getAttribute('data-testid')).toBe('guide-later')

    await renderStep(ONE_OF_ONE, 'add', 1)
    expect(words('step-bar')).toContain('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()
    expect(q('guide-next')!.getAttribute('href')).toBe(`#${joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'add', 3)}`)
    expect(doc.querySelector('.screen-bar__back')!.getAttribute('href')).toBe(`#${joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'add', 1)}`)

    const s3 = await renderStep(ONE_OF_ONE, 'add', 2)
    expect(words('step-bar')).toContain('Step 3 of 3')
    expect(q('guide-next')).toBeNull()
    expect(q('guide-foot')!.children[0].getAttribute('data-testid')).toBe('step-bar')
    expect(q('guide-foot')!.children[1].getAttribute('data-testid')).toBe('guide-open')
    const exp = q('guide-link-exposure')!
    const appLink = q('guide-link-safe-app')!
    expect(exp.getAttribute('href')).toBe(`https://winterlock.eth.limo/check/#/sep:${REGULAR_ONE_SAFE}`)
    expect(exp.getAttribute('target')).toBe('_blank')
    expect(exp.getAttribute('rel')).toBe('noopener noreferrer')
    expect(appLink.getAttribute('href')).toBe(`https://app.safe.global/settings/setup?safe=sep:${REGULAR_ONE_SAFE}`)
    expect(appLink.getAttribute('target')).toBe('_blank')
    expect(appLink.getAttribute('rel')).toBe('noopener noreferrer')
    await act(() => q('guide-open')!.click())
    expect(s3.opened).toBe(1)
  })

  it('Add a key and raise the threshold (full screen): 1 of 1 to 2 of 2, explains higher than old signers and lock-out risk', async () => {
    await renderStep(ONE_OF_ONE, 'raise', 0)
    expect(words('step-bar')).toContain('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('2 of 2')
    expect(words('guide-copy-text')).toContain('1 of 1 to 2 of 2')
    expect(words('guide-copy-text')).toContain('higher than the number of old signers')
    expect(words('guide-risk')).toContain('every signer must sign')
    expect(words('guide-risk')).toContain('Losing one key locks the Safe')

    await renderStep(ONE_OF_ONE, 'raise', 1)
    expect(words('step-bar')).toContain('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(words('guide-copy-text')).toContain('2 of 2')
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()

    await renderStep(ONE_OF_ONE, 'raise', 2)
    expect(words('step-bar')).toContain('Step 3 of 3')
    expect(q('guide-link-exposure')).not.toBeNull()
    expect(q('guide-link-safe-app')).not.toBeNull()
  })

  it('Rotate a signer (recommended, full screen): Winterlock signer takes the old one’s place, 1 of 1 stays 1 of 1', async () => {
    await renderStep(ONE_OF_ONE, 'rotate', 0)
    expect(words('step-bar')).toContain('Step 1 of 3')
    expect(words('guide-example-before')).toContain('1 of 1')
    expect(words('guide-example-after')).toContain('1 of 1')
    expect(words('guide-copy-text')).toContain('takes the old one’s place')
    expect(words('guide-copy-text')).toContain('1 of 1 stays 1 of 1')

    await renderStep(ONE_OF_ONE, 'rotate', 1)
    expect(words('step-bar')).toContain('Step 2 of 3')
    expect(words('guide-copy-text')).toContain('Safe’s app')
    expect(q('guide-copy-text')!.querySelector('code')!.getAttribute('title')).toBe(PROPOSER.address)
    expect(q('guide-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(q('guide-copy')).not.toBeNull()

    await renderStep(ONE_OF_ONE, 'rotate', 2)
    expect(words('step-bar')).toContain('Step 3 of 3')
    expect(words('guide-copy-text')).toContain('This locks your signers')
    expect(q('guide-link-exposure')).not.toBeNull()
    expect(q('guide-link-safe-app')).not.toBeNull()
  })
})

describe('the protection guide: 3 of 5 Safe (real numbers)', () => {
  it('calculates real numbers: 3 of 5 to 3 of 6 (add), 3 of 5 to 6 of 6 (raise), 3 of 5 replacing 3 old signers (rotate)', async () => {
    const g = guideNumbers(THREE_OF_FIVE)
    expect([g.addAfterN, g.raiseTo, g.raiseAfterN, g.allMustSign, g.toReplace, g.oldLeft]).toEqual([6, 6, 6, true, 3, 2])

    await renderModal(THREE_OF_FIVE, { initialMode: 'choose' })
    expect(words('guide-status')).toBe('This Safe is 3 of 5, and none of its 5 signers is designed to resist quantum computers.')
    expect(words('guide-path-add')).toContain('3 of 5 to 3 of 6')
    expect(words('guide-path-raise')).toContain('3 of 5 to 6 of 6')
    expect(words('guide-path-rotate')).toContain('3 of 5 stays 3 of 5')

    await renderStep(THREE_OF_FIVE, 'add', 0)
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('3 of 6')
    expect(words('guide-copy-text')).toContain('3 of 5 to 3 of 6')

    await renderStep(THREE_OF_FIVE, 'raise', 0)
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('6 of 6')
    expect(words('guide-copy-text')).toContain('3 of 5 to 6 of 6')
    expect(words('guide-copy-text')).toContain('(5)')
    expect(words('guide-risk')).toContain('6 of 6')

    await renderStep(THREE_OF_FIVE, 'rotate', 0)
    expect(words('guide-example-before')).toContain('3 of 5')
    expect(words('guide-example-after')).toContain('3 of 5')
    expect(words('guide-copy-text')).toContain('Replace 3 old signers')
    expect(words('guide-copy-text')).toContain('2 old signers left can’t reach 3')
  })
})

describe('signer already in vs only watching', () => {
  it('skips the signer question and marks “Add a key” as Done when your Winterlock signer is already in the Safe', async () => {
    await renderModal(SIGNER_ALREADY_IN)
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
    expect(words('guide-status')).toContain('2 of 3')
    expect(words('guide-status')).toContain('already in')
    expect(words('guide-add-done')).toBe('Done')

    await renderStep(SIGNER_ALREADY_IN, 'add', 0)
    expect(words('guide-add-done')).toBe('Done')
    expect(words('guide-copy-text')).toContain('one of the Safe’s 3 signers')
    expect(words('guide-copy-text')).toContain('can still sign without it')

    // Raise doesn't add a duplicate signer: 2 of 3 to 3 of 3
    await renderStep(SIGNER_ALREADY_IN, 'raise', 0)
    expect(words('guide-example-after')).toContain('3 of 3')
    expect(words('guide-copy-text')).toContain('2 of 3 to 3 of 3')

    // Rotate asks to replace 1 more old signer so fewer than 2 are left
    await renderStep(SIGNER_ALREADY_IN, 'rotate', 0)
    expect(words('guide-copy-text')).toContain('Replace 1 old signer')
  })

  it('on DoneScreen of a joined Safe that still isn’t protected, “See how to protect it” opens the modal; picking a path goes full screen', async () => {
    await openState('join-done', 'join-guide-open')
    expect(words('join-guide-open')).toBe(JOIN_TEXTS.seeGuide)
    await act(() => q('join-guide-open')!.click())
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
    expect(words('guide-add-done')).toBe('Done')
    await act(() => q('guide-path-rotate')!.click())
    expect(place.hash).toBe(joinGuideRoute(CHAIN, SAFE, 'rotate', 1))
    onlyRead()
  })

  it('only watching: adds Safe to watch, opens one-time signer modal, Yes -> paths -> full screen (no modal), No -> Ask to be added', async () => {
    const app = await openState('join-one-key', 'join-name')
    expect(words('join-watch')).toBe('Watch this Safe')

    // Name it and watch it -> saved in IndexedDB and navigates to /guide
    const nameInput = q('join-name')! as MiniElement & { value: string }
    nameInput.value = 'My Safe'
    await act(() => void nameInput.dispatchEvent(new DomEvent('input', { bubbles: true })))
    await act(() => q('join-watch')!.click())
    await until(() => place.hash === joinGuideRoute(CHAIN, REGULAR_ONE_SAFE))

    const saved = await joinedSafes(app.env.db)
    const entry = saved.find((s) => s.chain === CHAIN && isAddressEqual(s.safe, REGULAR_ONE_SAFE))
    expect(entry?.name).toBe('My Safe')

    // Render the guide route: one-time modal opens asking if you already sign for it
    await act(() => render(h(AppContext.Provider, { value: app }, page(joinGuideRoute(CHAIN, REGULAR_ONE_SAFE), { owner: OWNER })), root as never))
    await until(() => q('guide-signer-yes'))
    expect(q('guide-over')!.getAttribute('data-view')).toBe('ask-signer')
    expect(words('join-watching')).toContain('You’re watching this Safe')
    expect(under().inert).toBe(true)

    // "Yes, with another wallet" -> 3 paths in the same modal -> picking a path navigates full screen
    await act(() => q('guide-signer-yes')!.click())
    expect(q('guide-over')!.getAttribute('data-view')).toBe('choose')
    await act(() => q('guide-path-rotate')!.click())
    expect(place.hash).toBe(joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'rotate', 1))

    // Rendering that path step shows full screen with NO modal and StepBar over bottom button
    await act(() => render(h(AppContext.Provider, { value: app }, page(joinGuideRoute(CHAIN, REGULAR_ONE_SAFE, 'rotate', 1), { owner: OWNER })), root as never))
    await until(() => q('guide-screen'))
    expect(q('guide-over')).toBeNull()
    expect(q('guide-foot')!.children[0].getAttribute('data-testid')).toBe('step-bar')
    expect(q('guide-foot')!.children[1].getAttribute('data-testid')).toBe('guide-next')

    // "No, I'm not a signer" from the one-time modal navigates to Ask to be added
    await act(() => render(h(AppContext.Provider, { value: app }, page(joinGuideRoute(CHAIN, REGULAR_ONE_SAFE), { owner: OWNER })), root as never))
    await until(() => q('guide-signer-no'))
    await act(() => q('guide-signer-no')!.click())
    expect(place.hash).toBe(joinRoute(CHAIN, REGULAR_ONE_SAFE, 'ask'))
    onlyRead()
  })
})

describe('a module enabled', () => {
  it('says a module can act without the signers on the modal chooser and Step 3 of every path, and lets a Safe with a module be watched', async () => {
    await openState('join-guide-module', 'guide-module')
    expect(words('guide-module')).toBe('A module can act without the signers.')
    onlyRead()

    for (const path of ['add', 'raise', 'rotate'] as GuidePath[]) {
      await renderStep({ ...ONE_OF_ONE, modules: 1 }, path, 2)
      expect(words('guide-module'), path).toBe('A module can act without the signers.')
    }

    // Multiple modules wording
    await renderModal({ ...ONE_OF_ONE, modules: 2 }, { initialMode: 'choose' })
    expect(words('guide-module')).toBe('2 modules can act without the signers.')

    // Safe with a module (where your Winterlock signer isn't on yet) can still be watched on SafeScreen
    await act(() => render(null, root as never))
    const app = await seeded('join-one-key')
    w.chain.safe(REGULAR_ONE_SAFE).modules = [MODULE]
    const route = joinRoute(CHAIN, REGULAR_ONE_SAFE)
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
      await renderStep(arbFacts, path, 2)
      const exp = q('guide-link-exposure')!
      expect(exp, path).not.toBeNull()
      expect(exp.getAttribute('href')).toBe(`https://winterlock.eth.limo/check/#/arb-sep:${REGULAR_ONE_SAFE}`)
      expect(exp.getAttribute('target')).toBe('_blank')
      expect(exp.getAttribute('rel')).toBe('noopener noreferrer')
      expect(q('guide-link-safe-app'), path).toBeNull()
    }
  })
})

describe('closing the guide on every view (Later and Escape)', () => {
  const modalModes: ModalMode[] = ['ask-signer', 'choose']

  it.each(modalModes)('modal %s: Later closes the modal, clears inert, and restores focus', async (initialMode) => {
    const hdl = await renderModal(ONE_OF_ONE, { initialMode })
    expect(q('guide-over')).not.toBeNull()
    expect(under().inert).toBe(true)
    await act(() => q('guide-later')!.click())
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
    expect(doc.activeElement?.getAttribute('data-testid')).toBe('under-btn')
    expect(hdl.closed).toBe(1)
  })

  it.each(modalModes)('modal %s: Escape closes the modal, clears inert, and restores focus', async (initialMode) => {
    const hdl = await renderModal(ONE_OF_ONE, { initialMode })
    expect(q('guide-over')).not.toBeNull()
    expect(under().inert).toBe(true)
    await escapeKey()
    expect(q('guide-over')).toBeNull()
    expect(under().inert).toBe(false)
    expect(doc.activeElement?.getAttribute('data-testid')).toBe('under-btn')
    expect(hdl.closed).toBe(1)
  })

  const fullSteps: [string, GuidePath, GuideStepIndex][] = [
    ['add-1', 'add', 0],
    ['add-2', 'add', 1],
    ['add-3', 'add', 2],
    ['raise-1', 'raise', 0],
    ['raise-2', 'raise', 1],
    ['raise-3', 'raise', 2],
    ['rotate-1', 'rotate', 0],
    ['rotate-2', 'rotate', 1],
    ['rotate-3', 'rotate', 2],
  ]

  it.each(fullSteps)('full-screen %s: Later and Escape both close the guide', async (_name, path, step) => {
    const hdl = await renderStep(ONE_OF_ONE, path, step)
    await act(() => q('guide-later')!.click())
    expect(hdl.closed).toBe(1)
    await escapeKey()
    expect(hdl.closed).toBe(2)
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

  it('GUIDE_TEXTS and JOIN_TEXTS never say “test Safe”, lowercase “safe”, “quantum-proof”, “owner”, “swap”, or “signer key”', () => {
    const all = [...sampleStrings(GUIDE_TEXTS), ...sampleStrings(JOIN_TEXTS)]
    expect(all.length).toBeGreaterThan(20)
    for (const s of all) {
      expect(s, s).not.toMatch(/\btest Safe\b/i)
      // Lowercase "safe" (excluding product name "Safe" / "Safe’s")
      expect(s, s).not.toMatch(/\bsafe\b/)
      expect(s, s).not.toMatch(/quantum-proof|quantum-safe/i)
      expect(s, s).not.toMatch(/\bowners?\b|\bswap/i)
      expect(s, s).not.toMatch(/\b(signer key|key signer|signing key)\b/i)
    }
  })

  it('section 65 in design/components.css uses tokens only (no raw hex colours or px values)', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const start = css.lastIndexOf('/* ===', css.lastIndexOf('   65. The Safe protection guide'))
    expect(start).toBeGreaterThan(0)
    const own = css.slice(start)
    for (const sel of ['.guide-over__panel', '.guide-over__tag', '.guide-example', '.guide-step', '.guide-step__title']) {
      expect(own, sel).toContain(`\n${sel} {`)
    }
    expect(own.replace(/\/\*[\s\S]*?\*\//g, '')).not.toMatch(/#[0-9a-f]{3,8}\b|\d+px/i)
  })
})

describe('routes sanity', () => {
  it('exposes play states and builds modal and full-screen guide routes', () => {
    expect(JOIN_SAMPLE.chain).toBe(CHAIN)
    expect(joinRoute(CHAIN, SAFE, 'guide')).toBe(joinGuideRoute(CHAIN, SAFE))
    expect(joinGuideRoute(CHAIN, SAFE, 'choose')).toBe(`/join/${CHAIN}/${SAFE}/guide/choose`)
    expect(joinGuideRoute(CHAIN, SAFE, 'rotate', 2)).toBe(`/join/${CHAIN}/${SAFE}/guide/rotate/2`)
  })
})

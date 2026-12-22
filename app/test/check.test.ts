// Check, the account menu's second row (screens/check.tsx; design/components.css, 63; Max, 21 Dec,
// #373): the menu's order; the field, for an address, a Safe and what is neither; what the check
// says of each; and under a Safe's check the way to move it to Winterlock, each step as the chain
// has it: a Safe you don't sign for, one your signer was added to, one whose old key is gone. Each
// screen is rendered in a page (test/mini-dom.ts) over the play page's chain, relayer and service,
// and every request it makes is looked at: it only reads.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, getAddress, zeroAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { migration } from '../src/lib/migrate'
import { ownerChangeData } from '../src/lib/owner-calls'
import { safeTx } from '../src/lib/safe'
import type { SafeSigners, Signer } from '../src/lib/safe-check'
import { SERVICES } from '../src/lib/services'
import { teamSelfCall } from '../src/lib/takeover'
import { page } from '../src/play/catalog'
import { STATES } from '../src/play/states'
import { CHECK_STATES } from '../src/play/states-check'
import { JOIN_SAMPLE } from '../src/play/states-join'
import { CHAIN, NOT_LISTED, OWNER, PROPOSER, SAFE, TEAMMATE, THIRD_OWNER, WALLET, type World, network, standIns } from '../src/play/world'
import { CHECK_TEXTS as T, CheckPage, checkRoute } from '../src/screens/check'
import { JOIN_TEXTS, type JoinPort, joinRoute } from '../src/screens/join'
import { SafeSwitch } from '../src/screens/switcher'
import { HeaderExtra, Screen } from '../src/ui'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
let w: World
let asked: { url: string; method: string }[]
/** the chains of the tests before, whose last reads may still come in */
const past = new Set<string>()
const place = { hash: '' }

beforeEach(() => {
  doc = new MiniDocument()
  const window = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', place)
  vi.stubGlobal('addEventListener', window.addEventListener.bind(window))
  vi.stubGlobal('removeEventListener', window.removeEventListener.bind(window))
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

/** The state's data, then every request from here on noted. */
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

async function until(done: () => unknown) {
  for (let i = 0; i < 300 && !done(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  expect(done(), 'shown').toBeTruthy()
}

/** The state's screen as rendered, once `shown` is on it. */
async function open(id: string, shown: string, port?: JoinPort) {
  const app = await seeded(id)
  const { route } = STATES.find((s) => s.id === id)!
  place.hash = `#${route}`
  const screen = port ? h(CheckPage, { p: route.split('/').filter(Boolean), owner: OWNER, port }) : page(route, { owner: OWNER })
  await act(() => render(h(AppContext.Provider, { value: app }, screen), root as never))
  await until(() => q(shown))
}

/** Only reads: the chain asked nothing that signs or sends, Safe's service only asked, the relayer
 * not at all. */
function onlyRead() {
  expect([...new Set(w.chain.asked.map((a) => a.method))].filter((m) => !/^eth_(call|getCode|getStorageAt|getTransactionCount|getBalance|chainId|blockNumber|getBlockByNumber)$/.test(m))).toEqual([])
  expect(asked.filter((a) => a.url.startsWith(w.relayer.url))).toEqual([])
  expect(asked.filter((a) => !a.url.startsWith(w.chain.rpcUrl)).filter((a) => a.method !== 'GET')).toEqual([])
}
const atService = () => asked.filter((a) => a.url.includes('api.safe.global'))

describe('the account menu', () => {
  it('has Check second, right under your wallet, then the Safes and Add a Safe last', async () => {
    const app = await seeded('join-switched')
    place.hash = `#/safe/${CHAIN}/${SAFE}/activity`
    await act(() => render(h(AppContext.Provider, { value: app }, h(HeaderExtra.Provider, { value: h(SafeSwitch, null) }, h(Screen, { title: 'Activity', children: null }))), root as never))
    await until(() => q('safe-switch')?.getAttribute('data-safe'))
    await act(() => q('safe-switch')!.click())
    const rows = [...q('safe-menu')!.querySelectorAll('a')].map((a) => [a.getAttribute('data-testid'), a.getAttribute('data-safe') ?? a.getAttribute('href')])
    expect(rows).toEqual([
      ['safe-option', WALLET],
      ['menu-check', '#/check'],
      ['safe-option', SAFE],
      ['menu-add-safe', '#/join'],
    ])
    expect(words('menu-check')).toBe('Check')
    await act(() => q('menu-check')!.click())
    expect(q('safe-menu')).toBeNull()
  })
})

describe('the field', () => {
  async function typed(text: string) {
    await open('check-ask', 'join-safe-input')
    const field = q('join-safe-input')! as MiniElement & { value: string }
    field.value = text
    await act(() => void field.dispatchEvent(new DomEvent('input', { bubbles: true })))
    await act(() => void doc.querySelector('form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
  }

  it('opens an address or a Safe on the wallet’s network, spaces and a network’s prefix aside', async () => {
    await typed(`  ${PROPOSER.address.toLowerCase()} `)
    expect(place.hash).toBe(checkRoute(CHAIN, PROPOSER.address))
    await act(() => render(null, root as never))
    await typed(`sep:${SAFE}`)
    expect(place.hash).toBe(checkRoute(CHAIN, SAFE))
  })

  it('says what isn’t an address, goes nowhere and reads nothing', async () => {
    await typed('my old safe')
    expect(place.hash).toBe('#/check')
    expect(words('join-safe-label')).toBe('Not an address: 0x and 40 hex digits')
    await act(() => render(null, root as never))
    // one letter's case changed in a checksummed address
    const at = [...SAFE].findIndex((c, i) => i > 1 && /[a-f]/.test(c))
    await typed(SAFE.slice(0, at) + SAFE[at].toUpperCase() + SAFE.slice(at + 1))
    expect(place.hash).toBe('#/check')
    expect(words('join-safe-label')).toBe('Checksum doesn’t match: look for a typo')
    await act(() => render(null, root as never))
    await typed('  ')
    expect(words('join-safe-label')).toBe('Enter an address or a Safe')
    expect(asked).toEqual([])
  })
})

describe('an address that isn’t a Safe', () => {
  it.each([
    ['check-address-signed', 'danger', 'Key · has signed', 'It has sent 4 transactions on Sepolia, so its public key is known.'],
    ['check-address-unseen', 'pending', 'No signature seen', '“Not seen” isn’t “never signed”'],
    ['check-address-hash', 'protected', 'Hash-based signer', 'A standard owner that signs with a hash-based key, designed to resist quantum computers.'],
    ['check-address-yours', 'unknown', 'Your Winterlock signer', 'That’s a label: the check can’t tell how it signs.'],
  ])('%s: %s, “%s”', async (id, state, line, why) => {
    await open(id, 'account-check')
    expect(q('account-check')!.getAttribute('data-state')).toBe(state)
    expect(words('account-check-line')).toBe(`Quantum check ${line}`)
    expect(words('account-check-why')).toContain(why)
    expect(words('check-on')).toContain('On Sepolia')
    // no way to move what isn't a Safe, and Safe's service doesn't hear of it
    expect(q('check-move')).toBeNull()
    expect(atService()).toEqual([])
    onlyRead()
  })

  it('a contract the check doesn’t know can’t be told; a key with a delegation is a key, never read as a Safe', async () => {
    const app = await seeded('check-address-signed')
    const show = async (address: Address) => {
      await act(() => render(h(AppContext.Provider, { value: app }, page(checkRoute(CHAIN, address), { owner: OWNER })), root as never))
      await until(() => q('account-check'))
      const line = words('account-check-line')
      await act(() => render(null, root as never))
      return line
    }
    const odd = getAddress('0x00000000000000000000000000000000000c0de1')
    w.chain.setCode(odd, '0x60806040')
    expect(await show(odd)).toBe('Quantum check Contract · can’t tell')
    w.chain.setCode(THIRD_OWNER, `0xef0100${zeroAddress.slice(2)}`)
    expect(await show(THIRD_OWNER)).toBe('Quantum check Key · has signed')
  })

  it('says why there is no answer where the endpoint gives none, and checks again', async () => {
    const app = await seeded('check-address-signed')
    w.chain.down = true
    await act(() => render(h(AppContext.Provider, { value: app }, page(checkRoute(CHAIN, PROPOSER.address), { owner: OWNER })), root as never))
    await until(() => q('safe-check-failure'))
    w.chain.down = false
    await act(() => q('safe-check-again')!.click())
    await until(() => q('account-check'))
  })
})

describe('a Safe, and the way to move it', () => {
  const at = () => ['move-add', 'move-try', 'move-replace'].map((id) => q(id)!.getAttribute('data-state') ?? null)
  const heading = (id: string) => q(id)!.querySelector('h3')!.textContent

  it('one you don’t sign for: your signer to add next, and that adding it alone doesn’t protect it; nothing done', async () => {
    await open('check-safe-old', 'check-move')
    expect(q('safe-check')!.getAttribute('data-verdict')).toBe('not-protected')
    expect(['move-add', 'move-try', 'move-replace'].map(heading)).toEqual(['Add your Winterlock signer', 'Add the Safe here and try it', 'Replace the old signer'])
    expect(at()).toEqual(['next', null, null])
    expect(q('move-add')!.getAttribute('aria-current')).toBe('step')
    expect(q('move-your-address')!.textContent.replace(/[^0-9a-zA-Z]/g, '')).toContain(OWNER)
    expect(words('move-add')).toContain('keep the threshold at 1.')
    expect(words('move-add')).toContain('The Safe goes from 1 of 1 to 1 of 2. The signer it has now can still sign without yours, so this step alone doesn’t protect it.')
    // nowhere to go before your signer is in it
    expect(q('move-open')).toBeNull()
    onlyRead()
  })

  it('one of three keys: the threshold kept at 2, and old signers replaced until fewer than 2 are left', async () => {
    await open('check-safe-three', 'check-move')
    expect(words('move-add')).toContain('The Safe goes from 2 of 3 to 2 of 4. The signers it has now can still sign without yours')
    expect(words('move-replace')).toContain('until fewer than 2 are left. Do it in Safe’s app'.replace('. Do', '.Do'))
  })

  it('one you sign for: added is done, the Safe to add here next, the old key named', async () => {
    await open('check-safe-added', 'check-move')
    expect(at()).toEqual(['done', 'next', null])
    expect(words('move-add')).toContain('The old signer can still sign without it, so this alone doesn’t protect the Safe.')
    expect(q('move-open')!.getAttribute('href')).toBe(`#${joinRoute(CHAIN, SAFE)}`)
    expect(words('move-open')).toBe(JOIN_TEXTS.use)
    expect(q('move-replace')!.querySelector('code')!.getAttribute('title')).toBe(PROPOSER.address)
    onlyRead()
  })

  it('says what replacing means before it asks for it, and no more once it is done', async () => {
    await open('check-safe-added', 'check-move')
    expect(words('move-locks')).toBe('This locks your signers: the old signer can’t change them anymore. Add every signer in Safe’s app first: the Winterlock Wallet can’t yet.')
    expect(q('move-replace')!.querySelector('p')!.getAttribute('data-testid')).toBe('move-locks')
    // what it says of this wallet is so: no change of a shared Safe's signers or threshold is signed
    for (const change of [{ kind: 'add', owner: THIRD_OWNER, threshold: 1 }, { kind: 'remove', owner: THIRD_OWNER, threshold: 1 }, { kind: 'swap', oldOwner: PROPOSER.address, newOwner: THIRD_OWNER }, { kind: 'threshold', threshold: 1 }] as const)
      expect(teamSelfCall(safeTx({ to: SAFE, nonce: 0n, data: ownerChangeData([PROPOSER.address, THIRD_OWNER], change) }), SAFE), change.kind).toContain('The wallet signs no such call for a shared Safe')
    await act(() => render(null, root as never))
    await open('check-safe-three', 'check-move')
    expect(words('move-locks')).toContain('the old signers can’t change them anymore')
    await act(() => render(null, root as never))
    await open('check-safe-replaced', 'check-move')
    expect(q('move-locks')).toBeNull()
  })

  it('one listed here but only watched, without this browser’s payment key: to add, not to open', async () => {
    const port = (keyed: boolean): JoinPort => ({ chain: CHAIN, read: async () => ({ signer: true, kinds: {} }), keyed: async () => keyed })
    await open('check-safe-replaced', 'move-open', port(false))
    // the list and the key read
    await act(() => new Promise((r) => setTimeout(r, 100)))
    expect(q('move-open')!.getAttribute('href')).toBe(`#${joinRoute(CHAIN, SAFE)}`)
    expect(words('move-open')).toBe(JOIN_TEXTS.use)
    await act(() => render(null, root as never))
    await open('check-safe-replaced', 'move-open', port(true))
    await until(() => words('move-open') === T.try.open)
    expect(q('move-open')!.getAttribute('href')).toBe(`#/safe/${CHAIN}/${SAFE}`)
  })

  it('one whose old key is gone, listed here: replaced is done, trying it never is; it opens the Safe', async () => {
    await open('check-safe-replaced', 'check-move')
    await until(() => words('move-open') === T.try.open)
    expect(at()).toEqual(['done', null, 'done'])
    expect(words('move-replace')).toContain('The Safe has no old signer left.')
    expect(q('move-open')!.getAttribute('href')).toBe(`#/safe/${CHAIN}/${SAFE}`)
    onlyRead()
  })

  it('has no steps where nothing is to replace, on your own wallet, and where the wallet can’t add the Safe, which says why', async () => {
    await open('check-safe-nothing', 'safe-check-verdict')
    expect(q('safe-check')!.getAttribute('data-verdict')).toBe('protected')
    expect(q('check-move')).toBeNull()
    await act(() => render(null, root as never))
    await open('check-safe-refused', 'join-refused')
    expect(words('join-refused')).toContain(JOIN_TEXTS.refused.module[0])
    expect(words('join-refused-said')).toBe(JOIN_TEXTS.refused.module[0])
    expect(q('move-add')).toBeNull()
  })

  it('in the wallet its own read decides: why it can’t be added, and which signers it labels Winterlock', async () => {
    const port = (read: JoinPort['read']): JoinPort => ({ chain: CHAIN, read })
    await open('check-safe-old', 'join-refused', port(async () => ({ refused: 'version', signer: false, kinds: {} })))
    expect(q('join-refused')!.getAttribute('data-why')).toBe('version')
    await act(() => render(null, root as never))
    // the other key labelled a Winterlock signer: no old signer left
    await open('check-safe-added', 'check-move', port(async () => ({ signer: true, kinds: { [PROPOSER.address.toLowerCase()]: { kind: 'winterlock' } } })))
    expect(at()).toEqual(['done', null, 'done'])
    await act(() => render(null, root as never))
    await open('check-safe-added', 'error', port(async () => Promise.reject(new Error('No answer.'))))
    expect(words('error')).toBe('No answer.')
    expect(q('check-move')).toBeNull()
  })

  it('the refusal is said in a live region there before the wallet’s read answers, empty until then', async () => {
    let answer!: (r: { refused: 'version'; signer: boolean; kinds: {} }) => void
    await open('check-safe-old', 'join-refused-said', { chain: CHAIN, read: () => new Promise((r) => (answer = r)) })
    const said = q('join-refused-said')!
    expect(said.getAttribute('aria-live')).toBe('polite')
    expect(said.textContent).toBe('')
    expect(q('check-move')).toBeNull()
    await act(() => answer({ refused: 'version', signer: false, kinds: {} }))
    await until(() => q('join-refused'))
    expect(q('join-refused-said')).toBe(said)
    expect(said.textContent).toBe(JOIN_TEXTS.refused.version[0])
  })

  it('where the wallet’s own read fails, “Check again” reads once more, and the steps are back', async () => {
    let reads = 0
    const read = async () => {
      if (reads++ === 0) throw new Error('No answer.')
      return { signer: true, kinds: {} }
    }
    await open('check-safe-added', 'check-again', { chain: CHAIN, read })
    expect(words('check-again')).toBe('Check again')
    await act(() => q('check-again')!.click())
    await until(() => q('check-move'))
    expect(q('error')).toBeNull()
    expect(q('check-again')).toBeNull()
    expect(reads).toBe(2)
    expect(at()).toEqual(['done', 'next', null])
  })
})

describe('where a Safe stands (lib/migrate.ts)', () => {
  const key = (address: Address): Signer => ({ address, kind: 'key', quantumSafe: false, signed: { state: 'not-known' }, delegated: false, published: false })
  const contract = (address: Address): Signer => ({ address, kind: 'contract', quantumSafe: null })
  const hash = (address: Address): Signer => ({ address, kind: 'hash-based', quantumSafe: true })
  const of = (threshold: number, signers: Signer[], verdict: SafeSigners['verdict'] = { kind: 'not-protected' }): SafeSigners => ({ chain: CHAIN, safe: SAFE, block: 1n, threshold, signers, verdict, wayForward: null, serviceHistory: { state: 'not-needed' }, modules: 0 })
  const [A, B] = [PROPOSER.address, THIRD_OWNER]

  it('replaced only once the old signers can’t reach the threshold; a contract nothing labels is an old signer', () => {
    expect(migration(of(1, [key(A)]), OWNER)).toEqual({ added: false, old: [A], replaced: false })
    expect(migration(of(1, [contract(OWNER), key(A)]), OWNER)).toEqual({ added: true, old: [A], replaced: false })
    expect(migration(of(2, [contract(OWNER), key(A), key(B)]), OWNER)).toEqual({ added: true, old: [A, B], replaced: false })
    expect(migration(of(2, [contract(OWNER), contract(TEAMMATE), key(B)]), OWNER)).toEqual({ added: true, old: [TEAMMATE, B], replaced: false })
    expect(migration(of(2, [contract(OWNER), contract(TEAMMATE), key(B)]), OWNER, { [TEAMMATE.toLowerCase()]: { kind: 'winterlock' } })).toEqual({ added: true, old: [B], replaced: true })
    expect(migration(of(2, [contract(OWNER), hash(TEAMMATE), key(B)]), OWNER)).toEqual({ added: true, old: [B], replaced: true })
  })

  it('no way for a Safe the check doesn’t take for one, or someone else’s with nothing to replace', () => {
    expect(migration(of(1, [key(A)], { kind: 'cannot-tell', reasons: ['unofficial-safe'] }), OWNER)).toBeNull()
    expect(migration(of(0, [key(A)], { kind: 'cannot-tell', reasons: ['no-threshold'] }), OWNER)).toBeNull()
    expect(migration(of(1, [hash(TEAMMATE)], { kind: 'protected' }), OWNER)).toBeNull()
  })
})

describe('the words, the play states and what Settings says', () => {
  it('never “never signed” but to deny it, never “owner” or “swap”', () => {
    const own = readFileSync(new URL('../src/screens/check.tsx', import.meta.url), 'utf8')
    const said = own.slice(own.indexOf('export const CHECK_TEXTS'), own.indexOf('export const checkRoute'))
    expect(said).not.toMatch(/never signed|\bowner|\bswap/i)
  })

  it('each state once in the catalog, on Check’s routes but the menu’s', () => {
    for (const s of CHECK_STATES) expect(STATES.filter((x) => x.id === s.id), s.id).toHaveLength(1)
    expect(CHECK_STATES.filter((s) => !/^\/check(\/|$)/.test(s.route)).map((s) => s.id)).toEqual(['check-menu'])
    expect(CHECK_STATES.find((s) => s.id === 'check-safe-three')!.route).toBe(checkRoute(CHAIN, NOT_LISTED.threeKeys))
    expect(JOIN_SAMPLE.chain).toBe(CHAIN)
  })

  it('Safe’s service: Settings names Check among what asks it', () => {
    const s = SERVICES.find((x) => x.id === 'safe-service')!
    expect(s.gets).toContain('the address of a Safe whose signers you check')
    expect(s.more.join(' ')).toContain('when you check any Safe with Check in the account menu')
  })

  it('has its own section of the design system (63)', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const own = css.slice(css.lastIndexOf('/* ===', css.lastIndexOf('   63. Check')))
    for (const c of ['.switcher__icon', '.migrate', '.migrate__step', '.migrate__title']) expect(own, c).toContain(`\n${c} {`)
    expect(own.replace(/\/\*[\s\S]*?\*\//g, '')).not.toMatch(/#[0-9a-f]{3,8}\b|\d+px/i)
  })
})

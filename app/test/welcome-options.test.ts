// The welcome's side doors back and the screens built before for its paths, in the wallet and on the
// play page (play/states-welcome.ts): round 3's doors and More options (screens/onboarding.tsx,
// `doors`; screens/side-doors.tsx) and its two intros. The play states and their routes in the catalog, and
// the welcome unchanged without its doors; the routes that start a setup (setupAt). Nothing here renders preact: the screens are called as functions and
// their trees walked, the components with hooks kept as nodes.
// Then Max's note on Q266 (Q274, Q275, Q276): More options cleaned up to one question and two
// choices, the intros' last line and Create wallet, and the panel over Home after creating, each
// path's end its own (screens/ready-over.tsx), rendered in a page (test/mini-dom.ts): its words and
// ways on, Home inert under it, and Done, Later and Escape closing it, focus back on Home.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { getSafeAccount, openDb } from '../src/lib/db'
import { page } from '../src/play/catalog'
import { STATES } from '../src/play/states'
import { DOORS, READY_OVER, WELCOME_STATES } from '../src/play/states-welcome'
import { CHAIN, WALLET, network, standIns } from '../src/play/world'
import { Welcome } from '../src/screens/onboarding'
import { OVER_TEXTS, type ReadyAt, ReadyOver } from '../src/screens/ready-over'
import { Intro, JOIN_SETUP, TEXTS, introAt, introWays, setupAt } from '../src/screens/side-doors'
import { Term, TurningMark, VersionLine } from '../src/ui'
import { Feedback } from '../src/feedback'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const KEPT = new Set<unknown>([Term, TurningMark, VersionLine, Feedback])
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function' && !KEPT.has(n.type)) return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const testid = (id: string) => (n: Node) => n.props['data-testid'] === id

describe('the play states', () => {
  it('list the welcome with its doors, round 3’s intros and the panel over Home at each path’s end, each in the catalog once', () => {
    expect(WELCOME_STATES.map((s) => s.id)).toEqual([
      'welcome-doors',
      'welcome-doors-more',
      'intro-wallet',
      'intro-safe',
      'home-ready-creating',
      'home-ready-create',
      'home-ready-wallet',
      'home-ready-safe',
      'home-ready-phone',
    ])
    for (const s of WELCOME_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
    // the play page still opens on the local wallet's welcome
    expect(STATES[0].id).toBe('first-open')
  })

  it('open the welcome with its doors and the intro each door opens', () => {
    const route = (id: string) => WELCOME_STATES.find((s) => s.id === id)!.route
    const doors = page(route('welcome-doors'), null) as Node
    expect(doors.type).toBe(Welcome)
    expect(doors.props.doors).toBe(true)
    for (const kind of ['wallet', 'safe']) {
      const intro = page(route(`intro-${kind}`), null) as Node
      expect(intro.type).toBe(Intro)
      expect(intro.props.kind).toBe(kind)
    }
  })

  it('go back to the welcome with its doors from their paths, not the local wallet’s (Q289)', async () => {
    DOORS.on = false
    expect((page('/', null) as Node).props.fixture).toBe(true)
    // a state of the doors' paths: the intros, More options
    for (const id of ['welcome-doors', 'welcome-doors-more', 'intro-wallet', 'intro-safe']) {
      DOORS.on = false
      await WELCOME_STATES.find((s) => s.id === id)!.seed!(null as never, null as never)
      const back = page('/', null) as Node
      expect([back.type, back.props.doors], id).toEqual([Welcome, true])
    }
    expect([introWays('wallet').back, introWays('safe').back]).toEqual(['/', '/'])
    // or once the welcome with its doors has shown
    DOORS.on = false
    page('/welcome/doors', null)
    expect((page('/', null) as Node).props.doors).toBe(true)
    DOORS.on = false
  })

  it('seed the wallet just made, alone and chosen, and put the panel over its Home until Home is left', async () => {
    const at: Record<string, ReadyAt> = { 'home-ready-creating': 'creating', 'home-ready-create': 'create', 'home-ready-wallet': 'wallet', 'home-ready-safe': 'safe', 'home-ready-phone': 'phone' }
    for (const [id, want] of Object.entries(at)) {
      const state = WELCOME_STATES.find((s) => s.id === id)!
      expect(state.route, id).toBe('/')
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await state.seed!(db, w)
      const device = (await getSafeAccount(db))!
      const over = page('/', device) as Node
      expect(over.type, id).toBe(ReadyOver)
      expect([over.props.at, over.props.receive], id).toEqual([want, `/safe/${CHAIN}/${WALLET}/receive`])
      // another screen ends it: Home again has no panel
      page(`/safe/${CHAIN}/${WALLET}/receive`, device)
      expect(READY_OVER.at).toBeNull()
      expect((page('/', device) as Node).type).not.toBe(ReadyOver)
    }
  })
})

describe('the welcome', () => {
  it('has no doors and no More options unless asked, as the play page’s local wallet shows it', () => {
    const plain = expand(Welcome({})) as Node
    for (const id of ['welcome-wallet', 'welcome-safe', 'welcome-more']) expect(find(plain, testid(id)), id).toHaveLength(0)
    expect(find(plain, testid('welcome-create'))).toHaveLength(1)
  })

  it('with its doors: round 3’s two side doors, each opening its intro, and More options cleaned up: the phone and a wallet to join, each under its question, no tips, no notes', () => {
    const w = expand(Welcome({ doors: true })) as Node
    expect(find(w, (n) => n.props.class === 'welcome__doors').map(text)).toEqual(['I have a walletI have a Safe'])
    expect(['/setup/start/wallet', '/setup/start/safe'].map(introAt)).toEqual(['wallet', 'safe'])
    // each door's setup (Q290): the path it came from, through the password and the review, for
    // the panel's end; More options' phone keeps the keys (Q285)
    expect(['/setup/start/create', introWays('wallet').next, introWays('safe').next, '/setup/device/phone'].map(setupAt)).toEqual(['create', 'wallet', 'safe', 'phone'])
    for (const path of ['/', '/setup/start/wallet', '/setup/start/safe', '/setup/start/phone', '/setup/start/create/next', '/setup/start/other/next', '/setup/device', '/setup/device/board', '/setup/device/usb', '/setup/device/phone/x'])
      expect(setupAt(path), path).toBeNull()
    const more = find(w, testid('welcome-more'))[0]
    expect(text(find(more, testid('go-setup')))).toBe('More options')
    expect(more.props.class).toContain('disclosure--link')
    const body = find(more, (n) => n.props.class === 'disclosure__body')[0]
    expect(text(find(body, testid('admin-ask')))).toBe('Where should your manager key live?')
    expect(find(body, testid('admin-choices')).flatMap((c) => find(c, (n) => n.type === 'button')).map(text)).toEqual(['An old phone with Winterlock Signer'])
    // nothing else: no term, no small print
    expect(find(body, (n) => n.type === Term || n.props.class === 't-small')).toEqual([])
    expect(find(body, (n) => n.type === 'p').map(text)).toEqual(['Where should your manager key live?', 'Is your wallet in another browser already?'])
    expect(find(body, testid('welcome-join')).map(text)).toEqual(['Join a wallet'])
    // no setup of its own: it opens in the wallet, behind the password (browser-wallet.tsx)
    expect(setupAt(JOIN_SETUP)).toBeNull()
  })
})

describe('the intros', () => {
  it('both say to create the wallet here first, the wallet’s before sending the funds in, and their button says so', () => {
    const first = { wallet: 1, safe: 2 }
    for (const kind of ['wallet', 'safe'] as const) {
      const intro = Intro({ kind }) as Node
      const lines = find(intro, testid('intro-lines'))[0]
      expect(kids(lines).map(text)[first[kind]], kind).toBe('First, create your Winterlock wallet here.')
      expect(kids(lines), kind).toHaveLength(3)
      expect(text(find(intro, testid('intro-next'))), kind).toBe('Create wallet')
    }
    expect(TEXTS.wallet.lines.at(-1)).toBe('Then send your funds into it from your other wallet.')
    expect(TEXTS.go).toBe('Create wallet')
  })
})

describe('the panel over Home, in a page', () => {
  let doc: MiniDocument
  let root: MiniElement
  const hash = { hash: '#/' }
  beforeEach(() => {
    doc = new MiniDocument()
    vi.stubGlobal('document', doc)
    vi.stubGlobal('window', {})
    vi.stubGlobal('location', hash)
    // the window's listeners hear what bubbles to the document, as a key does
    vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
    vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
    hash.hash = '#/'
    root = doc.body.appendChild(doc.createElement('div'))
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    vi.unstubAllGlobals()
  })

  const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
  const RECEIVE = `/safe/${CHAIN}/${WALLET}/receive`
  let closed = 0
  /** Home stood for by a screen with one button, the panel over it at `at`. */
  async function show(at: ReadyAt) {
    closed = 0
    const home = h('main', { 'data-testid': 'home' }, h('button', { type: 'button', 'data-testid': 'home-first' }, 'Account'))
    await act(() => render(h(ReadyOver, { at, receive: RECEIVE, onClose: () => closed++, children: home }), root as never))
  }
  const under = () => doc.querySelector('.ready-under')!
  const buttons = () => [...(q('ready-over')?.querySelectorAll('button') ?? [])].map((b) => b.textContent)
  const escape = () => act(() => void doc.activeElement!.dispatchEvent(new DomEvent('keydown', { bubbles: true, key: 'Escape' })))

  it('while the wallet is made: the mark and “Creating your wallet…”, no button; Home inert, Escape closes nothing', async () => {
    await show('creating')
    expect(q('ready-over-words')!.textContent).toBe('Creating your wallet…')
    expect(q('ready-over')!.querySelector('.ready-over__mark')).not.toBeNull()
    expect(buttons()).toEqual([])
    expect(under().inert).toBe(true)
    expect(doc.activeElement?.getAttribute('role')).toBe('dialog')
    await escape()
    expect(q('ready-over')).not.toBeNull()
    expect(closed).toBe(0)
  })

  it('each path’s end: its words and its ways on, the first focused', async () => {
    const want: Record<Exclude<ReadyAt, 'creating'>, [string, string[]]> = {
      create: ['Your wallet is ready.', ['Done']],
      wallet: ['Your wallet is ready.Next, send your coins here from your other wallet.', ['Show my address', 'Later']],
      safe: ['Your wallet is ready.Next, add your Safe to sign for it here.', ['Add your Safe', 'Later']],
      phone: ['Your wallet is ready.Your keys stay on your phone. It approves each payment and message.', ['Done']],
    }
    for (const [at, [words, ways]] of Object.entries(want)) {
      await show(at as ReadyAt)
      expect(q('ready-over')!.getAttribute('data-at'), at).toBe(at)
      expect(q('ready-over-words')!.textContent, at).toBe(words)
      expect(buttons(), at).toEqual(ways)
      expect(doc.activeElement?.textContent, at).toBe(ways[0])
      expect(under().inert, at).toBe(true)
      await act(() => render(null, root as never))
    }
    expect(OVER_TEXTS.ends.phone.go).toBe('Done')
  })

  it('Done, Later and Escape close it: Home no longer inert, focus on its first control', async () => {
    for (const [at, close] of [
      ['create', () => (q('ready-over-done') as MiniElement).click()],
      ['wallet', () => (q('ready-over-later') as MiniElement).click()],
      ['phone', () => void doc.activeElement!.dispatchEvent(new DomEvent('keydown', { bubbles: true, key: 'Escape' }))],
    ] as const) {
      await show(at)
      await act(close)
      expect(q('ready-over'), at).toBeNull()
      expect(under().inert, at).toBe(false)
      expect(doc.activeElement?.getAttribute('data-testid'), at).toBe('home-first')
      expect(closed, at).toBe(1)
      await act(() => render(null, root as never))
    }
  })

  it('the side doors’ buttons go on: Show my address to Receive, Add your Safe to Add a Safe', async () => {
    await show('wallet')
    await act(() => (q('ready-over-go') as MiniElement).click())
    expect(hash.hash).toBe(RECEIVE)
    await act(() => render(null, root as never))
    await show('safe')
    await act(() => (q('ready-over-go') as MiniElement).click())
    expect(hash.hash).toBe('/join')
  })
})

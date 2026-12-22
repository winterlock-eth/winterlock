// Adding a Safe (screens/join.tsx; design/components.css, 55): the switcher's "Add a Safe", the Safes
// you sign for and by address, the Safe and its step bar, its name marked missing as you go on
// without one (Q243), as a rename in the switcher marks it, this browser's key for it in plain words,
// the review, sending and end, the ask, why a Safe can't be added (from its version and settings as
// read, or as the play page's route names it), the words, the design copy's rules and the play states.
// Nothing here renders preact: the hooks are a first render's, so the screens are called as
// functions and their trees walked, the components with effects kept as nodes.

import { readFileSync } from 'node:fs'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { TEXTS as MENU } from '../src/lib/account-menu'
import { page } from '../src/play/catalog'
import { JOIN_GRANT, JOIN_SAMPLE, JOIN_STATES } from '../src/play/states-join'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, NOT_LISTED, OWNER, PROPOSER, SAFE, THIRD_OWNER } from '../src/play/world'
import { KEY_TIPS } from '../src/screens/key-terms'
import { DEFAULT_HANDLER, type SafeSettings } from '../src/lib/safe-settings'
import { SAFE_141, SAFE_141_CODE } from '../src/lib/solo'
import { SafeSettingsView } from '../src/screens/guards'
import { JOIN_TEXTS, type JoinPort, JoinPage, joinRoute, routeRefusal } from '../src/screens/join'
import { SafeCheck } from '../src/screens/safe-check'
import { RenameForm, Who } from '../src/screens/switcher'
import { AddrBlocks, AddrPic, Chevron, Glyph, HoldButton, NetworkMark, NetworkMarks, Progress, Screen, ScreenFoot, ShortAddr, Term } from '../src/ui'

// `now`: the Safe's check as read, the port's own read (JoinRead, or { failed }), the name as typed
// and its field marked missing, in place of a first render's; its version and settings as read
// (guards.tsx, useSafeSettings: undefined while they read), and the reason their read failed;
// `set`, what the screen set since; `effects`, whether effects run as rendered
const now = vi.hoisted(() => ({
  check: undefined as unknown,
  own: undefined as unknown,
  name: undefined as string | undefined,
  missing: undefined as boolean | undefined,
  settings: undefined as unknown,
  settingsError: null as string | null,
  book: undefined as unknown,
  set: [] as unknown[],
  effects: false,
}))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const first = typeof v === 'function' ? (v as () => unknown)() : v
    const shown = now.check && (first as { kind?: string } | null)?.kind === 'reading' ? now.check : now.name !== undefined && first === '' ? now.name : now.missing !== undefined && first === false ? now.missing : now.own !== undefined && first === undefined ? now.own : now.book !== undefined && first === null ? now.book : first
    return [shown, (x: unknown) => now.set.push(x)]
  },
  useEffect: (f: () => void) => {
    if (now.effects) f()
  },
  useRef: (v: unknown) => ({ current: v }),
}))
/** Safe 1.4.1 L2 behind its 1.4.1 proxy, on its 1.4.1 handler, nothing else: the setup the wallet signs for. */
const SETUP: SafeSettings = { codeHash: SAFE_141_CODE.SafeProxy, singleton: SAFE_141.singletonL2, modules: [], moreModules: false, guard: null, moduleGuard: null, fallbackHandler: SAFE_141.fallbackHandler }
now.settings = SETUP
afterEach(() => {
  now.check = undefined
  now.own = undefined
  now.name = undefined
  now.missing = undefined
  now.settings = SETUP
  now.settingsError = null
  now.book = undefined
  now.set = []
  now.effects = false
})
vi.mock('../src/app', async (orig) => ({ ...(await orig<typeof import('../src/app')>()), useApp: () => ({ env: { db: {} } }) }))
vi.mock('../src/screens/guards', async (orig) => ({ ...(await orig<typeof import('../src/screens/guards')>()), useSafeSettings: () => ({ s: now.settings, error: now.settingsError, reread: () => {} }) }))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const KEPT = new Set<unknown>([Screen, ScreenFoot, HoldButton, NetworkMark, NetworkMarks, Progress, Term, SafeCheck, SafeSettingsView, AddrBlocks, AddrPic, Who, ShortAddr, Glyph, Chevron])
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
const screenOf = (route: string) => expand(JoinPage({ p: route.split('/').filter(Boolean), owner: OWNER, port: JOIN_SAMPLE })) as Node
const T = JOIN_TEXTS
/** The check as read: you among its signers. */
const READ = { kind: 'read', result: { signers: [{ address: OWNER }] } }

describe('the switcher’s “Add a Safe”', () => {
  it('ends the account menu and opens #/join, in the catalog', () => {
    expect(MENU.add).toBe('Add a Safe')
    const switcher = readFileSync(new URL('../src/screens/switcher.tsx', import.meta.url), 'utf8')
    expect(switcher).toContain('href="#/join" data-testid="menu-add-safe"')
    const shown = page('/join/11155111/0x0000000000000000000000000000000000000001/key', { owner: OWNER } as never) as Node
    expect(shown.type).toBe(JoinPage)
    expect(shown.props.p).toEqual(['join', '11155111', '0x0000000000000000000000000000000000000001', 'key'])
  })
})

describe('Add a Safe', () => {
  it('starts with two choices: a test Safe with Winterlock signers, or a regular Safe', () => {
    const s = screenOf('/join')
    expect(s.type).toBe(Screen)
    expect(s.props.title).toBe('Add a Safe')
    const testChoice = find(s, testid('join-choice-test'))[0]
    const regularChoice = find(s, testid('join-choice-regular'))[0]
    expect(testChoice.props.href).toBe('#/join/test')
    expect(text(testChoice)).toContain('A test Safe with Winterlock signers')
    expect(regularChoice.props.href).toBe('#/join/regular')
    expect(text(regularChoice)).toContain('A regular Safe')
    expect(text(regularChoice)).toContain('It has no hash-based signers yet. Add it here to watch it, then see how to protect it.')
  })

  it('under test Safe, lists the Safes you sign for, each with its networks and threshold, then one by address or by its code', () => {
    const s = screenOf('/join/test')
    expect(s.type).toBe(Screen)
    expect(s.props.title).toBe('Add a Safe')
    expect(s.props.back).toBe('/join')
    expect(find(s, (n) => n.props.class === 'join__head').map(text)).toEqual(['Safes you sign for', 'Add by address'])
    const rows = find(s, testid('join-found'))
    expect(rows.map((r) => r.props['data-safe'])).toEqual(JOIN_SAMPLE.found.map((f) => f.safe))
    expect(rows.map((r) => r.props.href)).toEqual(JOIN_SAMPLE.found.map((f) => `#${joinRoute(f.chain, f.safe)}`))
    expect(find(s, testid('join-found-threshold')).map(text)).toEqual(['2 of 3', '3 of 3'])
    expect(find(s, (n) => n.type === Who).map((n) => (n.props.lines as { chains: number[] }).chains)).toEqual([[CHAIN, 84532], [CHAIN]])
    expect(find(s, testid('join-safe-input'))).toHaveLength(1)
    expect(find(s, testid('join-scan'))[0].props.href).toBe('#/join/scan')
  })

  it('under regular Safe, asks for the Safe’s address with its lead line', () => {
    const s = screenOf('/join/regular')
    expect(s.type).toBe(Screen)
    expect(s.props.title).toBe('A regular Safe')
    expect(s.props.back).toBe('/join')
    expect(text(s)).toContain('It has no hash-based signers yet. Add it here to watch it, then see how to protect it.')
    expect(find(s, testid('join-safe-input'))).toHaveLength(1)
  })

  it('scans with the camera’s stage and the loading bands while it looks', () => {
    const s = screenOf('/join/scan')
    expect(s.props.data).toEqual({ step: 'scan' })
    expect(find(s, testid('join-camera'))[0].props.class).toBe('qr-frame__stage')
    expect(find(s, (n) => n.type === Progress)[0].props.step).toEqual({ label: 'Looking for a code' })
  })
})

describe('joining a Safe you sign for', () => {
  it('goes the Safe, this browser’s key, the review, each with its step bar; then sending and the end, with none', () => {
    const steps = (step?: string) => screenOf(joinRoute(CHAIN, SAFE, step)).props.steps as { steps: string[]; at: number } | null
    expect(steps()).toEqual({ label: 'Add a Safe', steps: ['The Safe', 'This browser’s key', 'Review'], at: 0 })
    expect(steps('key')?.at).toBe(1)
    expect(steps('review')?.at).toBe(2)
    expect(steps('sending')).toBeUndefined()
    expect(steps('done')).toBeUndefined()
  })

  it('shows the Safe’s address, networks and its check; the name and Add this Safe wait for the check', () => {
    const s = screenOf(joinRoute(CHAIN, SAFE))
    expect(s.props.title).toBe('Safe')
    expect(find(s, (n) => n.type === AddrBlocks)[0].props.value).toBe(SAFE)
    expect(text(find(s, testid('join-on'))[0])).toBe('On Sepolia and Base Sepolia')
    // its logos under the address stack as the bar's, Ethereum first and on top (Max, Q301)
    expect(find(find(s, testid('join-on'))[0], (n) => n.type === NetworkMarks).map((n) => n.props.firstOnTop)).toEqual([true])
    expect(find(s, testid('join-name'))).toHaveLength(0)
    const check = find(s, (n) => n.type === SafeCheck)[0]
    expect(check.props).toMatchObject({ chain: CHAIN, safe: SAFE, you: OWNER, modulesSaid: false })
    const use = find(s, testid('join-use'))[0]
    expect(text(use)).toBe('Add this Safe')
    expect(use.props.disabled).toBe(true)
    expect(use.props['aria-describedby']).toBeUndefined()
  })

  it('opens at a Safe’s address alone (/join/<Safe>, the tester page’s Add your Safe) on the port’s network, checked as one typed; anything else, Add a Safe', () => {
    const at = screenOf(`/join/${SAFE}`)
    const typed = screenOf(joinRoute(JOIN_SAMPLE.chain, SAFE))
    expect([at.type, at.props.title, at.props.back, at.props.data]).toEqual([typed.type, typed.props.title, '/join', typed.props.data])
    expect(find(at, (n) => n.type === AddrBlocks)[0].props.value).toBe(SAFE)
    expect(find(at, (n) => n.type === SafeCheck)[0].props).toMatchObject({ chain: JOIN_SAMPLE.chain, safe: SAFE, you: OWNER })
    // its steps go on its network's routes, as from a typed address
    expect(find(screenOf(`/join/${SAFE.toLowerCase()}`), (n) => n.type === SafeCheck)[0].props.safe).toBe(SAFE)
    // a mixed-case address that isn't its checksum, as the field refuses one
    const i = SAFE.slice(2).search(/[a-fA-F]/) + 2
    const miscased = SAFE.slice(0, i) + (SAFE[i] === SAFE[i].toLowerCase() ? SAFE[i].toUpperCase() : SAFE[i].toLowerCase()) + SAFE.slice(i + 1)
    for (const route of ['/join/0x12', `/join/${SAFE.slice(0, -1)}`, `/join/${miscased}`])
      expect(find(screenOf(route), testid('join-choice-test')), route).toHaveLength(1)
  })

  it('once the check has read, asks for a name over it; Add this Safe, enabled, marks it missing when tapped without one (Q243)', () => {
    now.check = READ
    const s = screenOf(joinRoute(CHAIN, SAFE))
    expect(s.props.steps).toMatchObject({ at: 0 })
    const label = find(s, (n) => n.type === 'label')[0]
    expect(find(label, (n) => n.props.class === 'field__label').map(text)).toEqual(['Name'])
    expect(find(label, (n) => n.props.class === 'field__hint').map(text)).toEqual(['Only you see it.'])
    expect(find(label, testid('join-name'))[0].props.placeholder).toBe('Safe')
    // the name before the check, in reading order
    const kids = (s.props.children as unknown[]).flat().filter(isNode)
    expect(kids.indexOf(label)).toBeLessThan(kids.findIndex((n) => n.type === SafeCheck))
    const use = find(s, testid('join-use'))[0]
    expect([use.type, text(use), use.props.disabled]).toEqual(['button', 'Add this Safe', false])
    // the tap: the field marked missing, the screen to the top first
    ;(use.props.onClick as () => void)()
    expect(now.set[0]).toBe(true)
    expect((now.set[1] as (t: { n: number; top: boolean }) => unknown)({ n: 0, top: false })).toEqual({ n: 1, top: true })
  })

  it('marks the name’s field missing: its edge and label in the danger colour, “Enter Name”; a name typed takes it away', () => {
    now.check = READ
    const field = (s: Node) => find(s, (n) => n.type === 'label')[0]
    const rest = field(screenOf(joinRoute(CHAIN, SAFE)))
    expect([rest.props.class, text(find(rest, (n) => n.props.class === 'field__label')[0]), find(rest, testid('join-name'))[0].props['aria-invalid']]).toEqual(['field', 'Name', undefined])
    now.missing = true
    const marked = field(screenOf(joinRoute(CHAIN, SAFE)))
    const input = find(marked, testid('join-name'))[0]
    expect([marked.props.class, text(find(marked, (n) => n.props.class === 'field__label')[0]), input.props['aria-invalid']]).toEqual(['field field--missing', 'Enter Name', true])
    expect(find(marked, (n) => n.props.class === 'field__hint').map(text)).toEqual(['Only you see it.'])
    const type = (value: string) => {
      now.set = []
      ;(input.props.onInput as (e: unknown) => void)({ target: { value } })
      return now.set
    }
    // spaces name nothing: still missing; a name clears it, then is kept as typed
    expect(type('  ')).toEqual(['  '])
    expect(type('Treasury')).toEqual([false, 'Treasury'])
    type('')
  })

  it('goes on once the Safe has a name, which titles the screen', () => {
    now.check = READ
    now.name = 'Treasury'
    const s = screenOf(joinRoute(CHAIN, SAFE))
    expect(s.props.title).toBe('Treasury')
    const use = find(s, testid('join-use'))[0]
    expect([use.type, use.props.href, use.props.disabled]).toEqual(['a', `#${joinRoute(CHAIN, SAFE, 'key')}`, undefined])
    now.name = '   '
    const unnamed = find(screenOf(joinRoute(CHAIN, SAFE)), testid('join-use'))[0]
    expect([unnamed.type, unnamed.props.href]).toEqual(['button', undefined])
  })

  it('stands in Max’s order (#372): the name on top, the address beside its picture, its networks, then the check and the way on', () => {
    now.check = READ
    const s = screenOf(joinRoute(CHAIN, SAFE))
    const parts = (s.props.children as unknown[])
      .flat()
      .filter(isNode)
      .map((n) => (n.type === 'label' ? 'name' : n.type === SafeCheck ? 'check' : n.type === ScreenFoot ? 'foot' : n.props['data-testid']))
      .filter((p) => p !== 'join-refused-said')
    expect(parts).toEqual(['name', 'join-safe', 'join-on', 'check', 'foot'])
    // the address in the wallet's format: its 32 px picture beside it in blocks, as Send's "To"
    const safe = find(s, testid('join-safe'))[0]
    expect(safe.props.class).toBe('addr-pic-row')
    expect(kids(safe).map((n) => (n as Node).type)).toEqual([AddrPic, AddrBlocks])
    expect(kids(safe).map((n) => (n as Node).props.address ?? (n as Node).props.value)).toEqual([SAFE, SAFE])
    expect((kids(safe)[0] as Node).props.size).toBe(32)
    // one who isn't a signer: the note over the check, under the networks
    now.check = { kind: 'read', result: { signers: [{ address: SAFE }] } }
    const out = screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    const order = (out.props.children as unknown[]).flat().filter(isNode).map((n) => (n.type === 'label' ? 'name' : n.type === SafeCheck ? 'check' : n.props['data-testid']))
    expect(order.filter((p) => ['name', 'join-safe', 'join-on', 'join-not-signer', 'check'].includes(p as string))).toEqual(['name', 'join-safe', 'join-on', 'join-not-signer', 'check'])
  })

  it('says “Add this Safe”, where it said “Use this Safe here”', () => {
    expect(JOIN_TEXTS.use).toBe('Add this Safe')
    const source = readFileSync(new URL('../src/screens/join.tsx', import.meta.url), 'utf8')
    expect(source).not.toContain('Use this Safe here')
  })

  it('names the signers from the address book, and offers the rest to it from their rows, once the book is read', () => {
    now.check = READ
    expect(find(screenOf(joinRoute(CHAIN, SAFE)), (n) => n.type === SafeCheck)[0].props.book).toBeUndefined()
    now.book = [{ address: PROPOSER.address, name: 'Alice' }]
    const book = find(screenOf(joinRoute(CHAIN, SAFE)), (n) => n.type === SafeCheck)[0].props.book as { name: (a: string) => string | null; said: string }
    expect([book.name(PROPOSER.address), book.name(PROPOSER.address.toLowerCase()), book.name(THIRD_OWNER)]).toEqual(['Alice', 'Alice', null])
    expect(book.said).toBe('')
  })

  it('labels the sample’s signers as the wallet’s read does: your Winterlock signer and two keys, for the check', () => {
    now.check = READ
    for (const safe of [SAFE, ALL_SIGN_SAFE]) {
      const kinds = find(screenOf(joinRoute(CHAIN, safe)), (n) => n.type === SafeCheck)[0].props.kinds as Record<string, { kind: string }>
      expect([kinds[OWNER.toLowerCase()].kind, kinds[PROPOSER.address.toLowerCase()].kind, kinds[THIRD_OWNER.toLowerCase()].kind]).toEqual(['winterlock', 'key', 'key'])
    }
    expect(find(screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys)), (n) => n.type === SafeCheck)[0].props.kinds).toBeUndefined()
  })

  it('“A key for this Safe”: the one sentence, then what it can and can’t do, a line each with its mark (Q228)', () => {
    const s = screenOf(joinRoute(CHAIN, SAFE, 'key'))
    expect(s.props.data).toEqual({ step: 'key' })
    expect(text(find(s, testid('join-key-lead'))[0])).toBe('This browser makes a new payment key that signs for this Safe alone.')
    const can = find(s, testid('join-key-can'))[0]
    expect(find(can, (n) => n.type === 'li').map((n) => [n.props.class, find(n, (g) => g.type === Glyph)[0].props.id, text(n)])).toEqual([
      ['state-mark state-mark--protected', 'state-yes', 'This key can sign this Safe’s transactions.'],
      ['state-mark state-mark--unknown', 'state-no', 'This key can’t sign for your wallet or any other Safe.'],
    ])
    expect(find(s, (n) => n.type === Term).map((n) => [text(n), n.props.tip])).toEqual([['payment key', KEY_TIPS.payment]])
    expect(find(s, testid('join-next'))[0].props.href).toBe(`#${joinRoute(CHAIN, SAFE, 'review')}`)
  })

  it('reviews the key, each network, who pays and how it is signed, then holds', () => {
    const s = screenOf(joinRoute(CHAIN, SAFE, 'review'))
    expect(find(find(s, testid('join-review'))[0], (n) => n.type === 'dt').map(text)).toEqual(['Adds', 'To'])
    expect(text(find(s, testid('join-review'))[0])).toContain('A payment key for this Safe')
    expect(find(s, testid('join-net')).map((n) => n.props['data-chain'])).toEqual([CHAIN, 84532])
    const pays = text(find(s, testid('join-pays'))[0])
    expect(pays).toContain('Paid by the relayer')
    expect(pays).toContain('Free on test networks')
    expect(pays).toContain('Your manager key')
    expect(find(s, (n) => n.type === Term).map(text)).toEqual(['payment key', 'manager key'])
    const hold = find(s, (n) => n.type === HoldButton)[0]
    expect(hold.props.label).toBe('Hold to add the key')
    expect(hold.props.tone).toBeUndefined()
    // two networks listed: one transaction each
    expect(text(s)).toContain(T.oneEach)
  })

  it('sends one transaction a network, then ends with what waits for your signature and the Safe to open', () => {
    const sending = screenOf(joinRoute(CHAIN, SAFE, 'sending'))
    expect(find(sending, testid('join-net')).map((n) => n.props['data-state'])).toEqual(['sent', 'done'])
    expect(text(sending)).toContain(T.oneEach)
    const done = screenOf(joinRoute(CHAIN, SAFE, 'done'))
    expect(done.props.title).toBe('You can sign for this Safe')
    expect(find(done, testid('join-net')).map((n) => n.props['data-state'])).toEqual(['done', 'done'])
    expect(text(find(done, testid('join-waits'))[0])).toBe('2 transactions wait for your signature.')
    expect(text(find(done, testid('join-open'))[0])).toBe('Open the Safe')
    expect(T.waits(0)).toBe('Nothing waits for your signature.')
    expect(T.waits(1)).toBe('1 transaction waits for your signature.')
  })
})

describe('a Safe you aren’t a signer of', () => {
  it('once its check has read, says so and asks for a name; Watch this Safe, enabled, marks it missing when tapped without one, as Use does (Q242, Q243)', () => {
    now.check = { kind: 'read', result: { signers: [{ address: SAFE }] } }
    const s = screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    expect(s.props.steps).toBeNull()
    expect(text(find(s, testid('join-not-signer'))[0])).toBe(`${T.notSigner} ${T.notSignerLead}`)
    expect(find(s, testid('join-name'))).toHaveLength(1)
    expect(find(s, testid('join-ask'))[0].props.href).toBe(`#${joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask')}`)
    const watch = find(s, testid('join-watch'))[0]
    expect([text(watch), watch.props.disabled]).toEqual(['Watch this Safe', undefined])
    ;(watch.props.onClick as () => void)()
    expect(now.set[0]).toBe(true)
    expect((now.set[1] as (t: { n: number; top: boolean }) => unknown)({ n: 0, top: false })).toEqual({ n: 1, top: true })
  })

  it('asks to be added with your signer address, what to ask once its check is read', () => {
    const s = screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask'))
    expect(s.props.title).toBe('Ask to be added')
    expect(find(s, (n) => n.type === AddrBlocks)[0].props.value).toBe(OWNER)
    expect(find(s, testid('join-ask-signers'))[0].props['data-ask']).toBe('reading')
    expect(find(s, testid('join-copy'))).toHaveLength(1)
    expect(find(s, testid('join-watch'))).toHaveLength(1)
  })

  it('Watch this Safe on the ask, with no name typed, goes back to the Safe, its name’s field marked there (Q243)', () => {
    vi.stubGlobal('location', { hash: '' })
    const watch = find(screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask')), testid('join-watch'))[0]
    ;(watch.props.onClick as () => void)()
    expect(location.hash).toBe(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    // the Safe's screen: nothing marked while its check reads; once read, marked once, at the top
    now.effects = true
    screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    expect(now.set).toEqual([])
    now.check = { kind: 'read', result: { signers: [{ address: SAFE }] } }
    screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    expect(now.set[0]).toBe(true)
    expect((now.set[1] as (t: { n: number; top: boolean }) => unknown)({ n: 0, top: false })).toEqual({ n: 1, top: true })
    now.set = []
    screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys))
    expect(now.set).toEqual([])
    vi.unstubAllGlobals()
  })
})

describe('a rename in the account menu (Q243)', () => {
  it('saves a name; left empty, marks its field missing, in view, and saves nothing', () => {
    const done: (string | null)[] = []
    const form = (name: string) => expand(RenameForm({ name, placeholder: 'Safe', done: (n) => done.push(n) })) as Node
    const submit = (f: Node) => (f.props.onSubmit as (e: unknown) => void)({ preventDefault: () => {} })
    submit(form('Ops'))
    expect(done).toEqual(['Ops'])
    submit(form('  '))
    expect(done).toEqual(['Ops'])
    expect(now.set[0]).toBe(true)
    // no scroll: the field is above Save
    expect((now.set[1] as (t: { n: number; top: boolean }) => unknown)({ n: 0, top: false })).toEqual({ n: 1, top: false })
    now.missing = true
    const marked = form('')
    const field = find(marked, (n) => n.type === 'label')[0]
    expect([field.props.class, text(find(field, (n) => n.props.class === 'field__label')[0]), find(field, testid('safe-rename-input'))[0].props['aria-invalid']]).toEqual(['field field--missing', 'Enter Name', true])
  })
})

describe('a Safe that can’t be added (Q233)', () => {
  const LINES = {
    module: ['Can’t add: this Safe has a module.', 'It has a module, an add-on that can move funds without its signers. To add it, remove the module in Safe’s app.'],
    guard: ['Can’t add: this Safe has a guard.', 'It has a guard, a contract that can block any transaction, yours too. To add it, remove the guard in Safe’s app.'],
    handler: ['Can’t add: this Safe has its own handler.', 'It checks signatures with its own handler, which could accept a signature you never made. To add it, ask its signers to switch back to Safe’s standard handler.'],
    version: ['Can’t add: the wallet doesn’t sign for this Safe’s version yet.', 'The wallet signs for Safe\u00a01.4.1 (L2) only.'],
    'module-guard': ['Can’t add: this Safe has a module guard.', 'A module guard checks each transaction a module makes and can block it. The wallet doesn’t sign for a Safe with one.'],
    'no-handler': ['Can’t add: this Safe has no fallback handler.', 'Sites can’t check the signatures of this Safe: it has no fallback handler. To add it, ask its signers to set Safe’s standard handler.'],
    'handler-version': [
      'Can’t add: the wallet doesn’t sign with this Safe’s handler yet.',
      'Its fallback handler is Safe’s own, from another version. The wallet signs with Safe’s\u00a01.4.1 handler only. To add it, ask its signers to switch to that one.',
    ],
  }
  /** The Safe's screen, its check read with `signers` (you among them where none are given) and
   * its version and settings `s`. */
  const screenWith = (s: Partial<SafeSettings>, safe = SAFE, signers = [{ address: OWNER }]) => {
    now.check = { kind: 'read', result: { signers } }
    now.settings = { ...SETUP, ...s }
    return screenOf(joinRoute(CHAIN, safe))
  }
  /** Nothing to go on with: no name, no step bar, no foot. */
  const noWayOn = (s: Node, why: string) => {
    expect(find(s, testid('join-name')), why).toHaveLength(0)
    expect(find(s, testid('join-foot')), why).toHaveLength(0)
    expect(s.props.steps, why).toBeNull()
  }

  it('keeps “Safe 1.4.1” together, so “1.4.1” never wraps alone at 320 px', () => {
    expect(T.refused.version[1]).toContain('Safe\u00a01.4.1')
    expect(T.refused['handler-version'][1]).toContain('Safe’s\u00a01.4.1')
  })

  it('says why from its version and settings as read, on the Safe’s own route, the first that applies', () => {
    const SINGLETON_141 = '0x41675C099F32341bf84BFc5382aF534df5C7461a'
    const OTHER = '0x5555555555555555555555555555555555555555'
    const cases: [Partial<SafeSettings>, keyof typeof LINES][] = [
      [{ singleton: SINGLETON_141 }, 'version'],
      [{ modules: [OTHER] }, 'module'],
      [{ guard: OTHER }, 'guard'],
      [{ moduleGuard: OTHER }, 'module-guard'],
      [{ fallbackHandler: null }, 'no-handler'],
      [{ fallbackHandler: OTHER }, 'handler'],
      [{ fallbackHandler: DEFAULT_HANDLER['1.3.0'].address }, 'handler-version'],
      // the version first
      [{ singleton: SINGLETON_141, modules: [OTHER] }, 'version'],
    ]
    for (const [settings, why] of cases) {
      const s = screenWith(settings)
      const note = find(s, testid('join-refused'))[0]
      expect(note?.props['data-why'], why).toBe(why)
      expect(text(note), why).toBe(`${LINES[why][0]} Why?`)
      // said in a polite live region, there before the check had read
      const said = find(s, testid('join-refused-said'))[0]
      expect([said.props['aria-live'], said.props.class, text(said)], why).toEqual(['polite', 'sr-only', LINES[why][0]])
      noWayOn(s, why)
    }
    // a module the check read, where the settings' read had none
    now.check = { kind: 'read', result: { signers: [{ address: OWNER }], modules: 1 } }
    now.settings = SETUP
    expect(find(screenOf(joinRoute(CHAIN, SAFE)), testid('join-refused'))[0].props['data-why']).toBe('module')
    // the setup the wallet signs for: no refusal, and the name and Use this Safe here
    const s = screenWith({})
    expect(find(s, testid('join-refused'))).toHaveLength(0)
    expect(text(find(s, testid('join-refused-said'))[0])).toBe('')
    expect(find(s, testid('join-name'))).toHaveLength(1)
    expect(find(s, testid('join-use'))[0].props.disabled).toBe(false)
  })

  it('refuses a Safe you aren’t a signer of too: no watching or asking', () => {
    const s = screenWith({ guard: '0x5555555555555555555555555555555555555555' }, NOT_LISTED.threeKeys, [{ address: SAFE }])
    expect(find(s, testid('join-refused'))[0].props['data-why']).toBe('guard')
    expect(find(s, testid('join-not-signer'))).toHaveLength(0)
    expect(find(s, testid('join-watch'))).toHaveLength(0)
    expect(find(s, testid('join-ask'))).toHaveLength(0)
    noWayOn(s, 'not a signer')
  })

  it('goes on with nothing while its version and settings read; where they couldn’t be read, says so', () => {
    now.check = READ
    now.settings = undefined
    const reading = screenOf(joinRoute(CHAIN, SAFE))
    expect(find(reading, testid('join-refused-said'))[0].props['aria-live']).toBe('polite')
    expect(find(reading, testid('join-name'))).toHaveLength(0)
    expect(find(reading, testid('join-use'))[0].props.disabled).toBe(true)
    expect(find(reading, (n) => n.type === SafeSettingsView)).toHaveLength(0)
    now.settingsError = 'Your RPC endpoint didn’t answer.'
    const failed = screenOf(joinRoute(CHAIN, SAFE))
    expect(find(failed, (n) => n.type === SafeSettingsView)[0].props).toMatchObject({ chain: CHAIN, safe: SAFE, part: 'rest' })
    expect(find(failed, testid('join-use'))[0].props.disabled).toBe(true)
    expect(find(failed, testid('join-refused'))).toHaveLength(0)
  })

  it('the play page’s route names a refusal whatever the settings; a name that is none is the Safe’s own', () => {
    expect(routeRefusal(undefined)).toBe('module')
    expect(routeRefusal('module-guard')).toBe('module-guard')
    for (const none of ['bogus', 'toString', '__proto__', '']) expect(routeRefusal(none), none).toBeUndefined()
    now.check = READ
    // no crash, and the Safe's own setup: here nothing to refuse
    const s = screenOf(joinRoute(CHAIN, SAFE, 'refused/bogus'))
    expect(find(s, testid('join-refused'))).toHaveLength(0)
    expect(find(s, testid('join-use'))[0].props.disabled).toBe(false)
    now.settings = { ...SETUP, guard: '0x5555555555555555555555555555555555555555' }
    expect(find(screenOf(joinRoute(CHAIN, SAFE, 'refused/bogus')), testid('join-refused'))[0].props['data-why']).toBe('guard')
  })

  it('says why the route names once the check has read, above it, with no name, step bar or way on', () => {
    for (const [why, [line, tip]] of Object.entries(LINES)) {
      now.check = undefined
      const reading = screenOf(joinRoute(CHAIN, SAFE, why === 'module' ? 'refused' : `refused/${why}`))
      expect(find(reading, testid('join-refused')), why).toHaveLength(0)
      now.check = READ
      const s = screenOf(joinRoute(CHAIN, SAFE, why === 'module' ? 'refused' : `refused/${why}`))
      const note = find(s, testid('join-refused'))[0]
      expect([note.props.class, note.props['data-why']]).toEqual(['note note--danger', why])
      const term = find(note, (n) => n.type === Term)[0]
      expect([text(note), text(term), term.props.tip]).toEqual([`${line} Why?`, 'Why?', tip])
      const kids = (s.props.children as unknown[]).flat().filter(isNode)
      expect(kids.indexOf(note), why).toBeLessThan(kids.findIndex((n) => n.type === SafeCheck))
      // the check's own note on a module left out where the refusal says it
      expect(find(s, (n) => n.type === SafeCheck)[0].props.modulesSaid, why).toBe(why === 'module')
      expect(find(s, testid('join-name')), why).toHaveLength(0)
      expect(find(s, testid('join-foot')), why).toHaveLength(0)
      expect(s.props.steps, why).toBeNull()
    }
  })
})

describe('the words', () => {
  /** a sentence's function called with counts, or else with networks */
  const call = (f: (...a: unknown[]) => unknown) => {
    try {
      return f(2, 3)
    } catch {
      return f([CHAIN, 84532])
    }
  }
  const all = (v: unknown): string[] => (typeof v === 'string' ? [v] : typeof v === 'function' ? all(call(v as (...a: unknown[]) => unknown)) : Array.isArray(v) ? v.flatMap(all) : v && typeof v === 'object' ? Object.values(v).flatMap(all) : [])
  it('say signer and never owner or swap, and never call a key a signer', () => {
    const words = all(T)
    for (const w of words) {
      expect(w, w).not.toMatch(/\bowners?\b|\bswap/i)
      expect(w, w).not.toMatch(/\b(signer key|key signer|signing key)\b/i)
    }
  })
})

describe('the design copy', () => {
  it('has Adding a Safe (55): the groups, their heading, a row led by a test network’s mark', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    for (const rule of ['.join {', '.join__group {', '.join__head {', '.join__group > .list {', '.list-row:has(> .net-mark) {', '.key-can {']) expect(css, rule).toContain(rule)
    // a name missing (4; Q243): the label red, the shake, never with reduced motion
    for (const rule of ['.field--missing > .field__label {', '.field.is-shaking {', '@keyframes field-shake {']) expect(css, rule).toContain(rule)
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    for (const token of ['--duration-shake:', '--shake:']) expect(tokens, token).toContain(token)
    // "A key for this Safe" B's picture, gone with A and B (Q228)
    expect(css).not.toContain('.key-pic')
  })
})

describe('the play states', () => {
  it('go in the order a member meets them, each in the catalog', () => {
    expect(JOIN_STATES.map((s) => s.id)).toEqual([
      'join-menu',
      'join-start',
      'join-find',
      'join-regular',
      'join-regular-safe',
      'join-mismatch-regular',
      'join-mismatch-test',
      'join-guide',
      'join-guide-add-1',
      'join-guide-add-2',
      'join-guide-add-3',
      'join-guide-raise-1',
      'join-guide-raise-2',
      'join-guide-raise-3',
      'join-guide-rotate-1',
      'join-guide-rotate-2',
      'join-guide-rotate-3',
      'join-guide-3of5',
      'join-guide-added',
      'join-guide-module',
      'join-scan',
      'join-name-empty',
      'join-name-missing',
      'join-name-filled',
      'join-yours',
      'join-signer-naming',
      'join-signer-named',
      'join-key',
      'join-review',
      'join-sending',
      'join-sending-unheld',
      'join-done',
      'join-home',
      'join-switched',
      'join-not-signer',
      'join-ask',
      'join-refused',
      'join-refused-guard',
      'join-refused-handler',
      'join-refused-version',
      'join-refused-module-guard',
      'join-refused-no-handler',
      'join-refused-handler-version',
    ])
    for (const s of JOIN_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
    expect(JOIN_STATES.find((s) => s.id === 'join-key')!.route).toBe(joinRoute(CHAIN, SAFE, 'key'))
    expect(JOIN_STATES.find((s) => s.id === 'join-yours')!.route).toBe(joinRoute(CHAIN, ALL_SIGN_SAFE))
    for (const id of ['join-signer-naming', 'join-signer-named']) expect([JOIN_STATES.find((s) => s.id === id)!.route, !!JOIN_STATES.find((s) => s.id === id)!.then], id).toEqual([joinRoute(CHAIN, SAFE), true])
    // the labels say the new words, never the old
    expect(JOIN_STATES.filter((s) => s.label.includes('Use this Safe here')).map((s) => s.id)).toEqual([])
    expect(JOIN_STATES.find((s) => s.id === 'join-ask')!.route).toBe(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask'))
    expect(JOIN_STATES.find((s) => s.id === 'join-refused')!.route).toBe(joinRoute(CHAIN, SAFE, 'refused'))
    expect(JOIN_STATES.find((s) => s.id === 'join-refused-guard')!.route).toBe(joinRoute(CHAIN, SAFE, 'refused/guard'))
  })

  it('give Add a Safe the wallet’s grant where the state asks for it, so /sending opened without the hold finds none', () => {
    const sending = joinRoute(CHAIN, SAFE, 'sending')
    expect(JOIN_STATES.find((s) => s.id === 'join-sending-unheld')!.route).toBe(sending)
    JOIN_GRANT.on = false
    const sample = page(sending, { owner: OWNER } as never) as Node
    expect(sample.type).toBe(JoinPage)
    expect((sample.props.port as JoinPort).grant).toBeUndefined()
    JOIN_GRANT.on = true
    const granted = page(sending, { owner: OWNER } as never) as Node
    expect((granted.props.port as JoinPort).grant).toBeTypeOf('function')
    // the screen it opens: the sentence and the way back to the review, nothing granted
    const s = expand(JoinPage(granted.props as never)) as Node
    expect(text(find(s, testid('join-sending'))[0])).toBe(T.unheld)
    JOIN_GRANT.on = false
  })
})

describe('the wallet’s port (screens/wallet-team.tsx)', () => {
  // the wallet's port: it finds, reads and grants; no fixed answers and no camera
  const port: JoinPort = { chain: CHAIN, find: async () => [], read: async () => ({ signer: true, kinds: {} }), grant: async () => {} }
  const walletScreen = (route: string) => expand(JoinPage({ p: route.split('/').filter(Boolean), owner: OWNER, port })) as Node
  const KINDS = { [OWNER.toLowerCase()]: { kind: 'winterlock' as const } }

  it('looks for the Safes you sign for while the port asks, with no Scan a QR code', () => {
    const s = walletScreen('/join/test')
    expect(find(s, (n) => n.type === Progress)[0].props.step).toEqual({ label: 'Looking for your Safes' })
    expect(find(s, testid('join-found'))).toHaveLength(0)
    expect(find(s, testid('join-scan'))).toHaveLength(0)
    expect(find(s, testid('join-safe-input'))).toHaveLength(1)
  })

  it('decides by its own read, the check beside it: your signer’s kinds go to the check; a name, then Use this Safe here', () => {
    // the check failed (a network it doesn't know): the wallet's read still decides
    now.check = { kind: 'failed', retry: false }
    now.own = { signer: true, kinds: KINDS }
    const s = walletScreen(joinRoute(CHAIN, SAFE))
    expect(s.props.steps).toMatchObject({ at: 0 })
    expect(find(s, (n) => n.type === SafeCheck)[0].props.kinds).toBe(KINDS)
    expect(find(s, testid('join-name'))).toHaveLength(1)
    expect(find(s, testid('join-use'))[0].props.disabled).toBe(false)
    expect(find(s, testid('join-refused'))).toHaveLength(0)
  })

  it('waits for its read: no name, Use this Safe here disabled', () => {
    now.check = READ
    const s = walletScreen(joinRoute(CHAIN, SAFE))
    expect(find(s, testid('join-name'))).toHaveLength(0)
    expect(find(s, testid('join-use'))[0].props.disabled).toBe(true)
  })

  it('says why it can’t be added as its read found it, whatever the route', () => {
    now.own = { refused: 'guard', signer: true, kinds: KINDS }
    for (const route of [joinRoute(CHAIN, SAFE), joinRoute(CHAIN, SAFE, 'refused/handler')]) {
      const s = walletScreen(route)
      expect(find(s, testid('join-refused'))[0].props['data-why']).toBe('guard')
      expect(find(s, testid('join-foot'))).toHaveLength(0)
    }
  })

  it('a Safe of another version (1.4.1 non-L2, 1.5.0, another proxy), as its read gives it: the refusal’s lines, no Watch or Ask', () => {
    // readJoin's answer for any of them: the version, and no signers read
    now.own = { refused: 'version', signer: false, kinds: {} }
    const s = walletScreen(joinRoute(CHAIN, SAFE))
    const refused = find(s, testid('join-refused'))[0]
    expect(refused.props['data-why']).toBe('version')
    expect(text(refused)).toBe(`${T.refused.version[0]} ${T.refusedWhy}`)
    expect(find(refused, (n) => n.type === Term)[0].props.tip).toBe(T.refused.version[1])
    expect(find(s, testid('join-not-signer'))).toHaveLength(0)
    expect(find(s, testid('join-foot'))).toHaveLength(0)
    expect(s.props.steps).toBeNull()
  })

  it('a Safe you aren’t a signer of, by its read: Ask to be added and Watch this Safe', () => {
    now.own = { signer: false, kinds: {} }
    const s = walletScreen(joinRoute(CHAIN, SAFE))
    expect(find(s, testid('join-not-signer'))).toHaveLength(1)
    expect(find(s, testid('join-ask'))).toHaveLength(1)
  })

  it('a read that failed says why, with no way on', () => {
    now.own = { failed: 'There’s no Safe at this address on this network.' }
    const s = walletScreen(joinRoute(CHAIN, SAFE))
    expect(text(find(s, (n) => n.props.role === 'alert')[0])).toBe('There’s no Safe at this address on this network.')
    expect(find(s, testid('join-foot'))).toHaveLength(0)
  })

  it('one network listed: no word of one transaction per network', () => {
    const review = walletScreen(joinRoute(CHAIN, SAFE, 'review'))
    expect(find(review, testid('join-net'))).toHaveLength(1)
    expect(text(review)).not.toContain(T.oneEach)
  })

  const withGrant = (route: string, grant: JoinPort['grant']) => expand(JoinPage({ p: route.split('/').filter(Boolean), owner: OWNER, port: { ...port, grant } })) as Node

  it('signs nothing as /sending opens without the hold in this page (a reload, another window, a visit): Try again goes back to the hold', () => {
    const grant = vi.fn(async () => {})
    now.effects = true
    const s = withGrant(joinRoute(CHAIN, SAFE, 'sending'), grant)
    expect(grant).not.toHaveBeenCalled()
    expect(text(find(s, testid('join-sending'))[0])).toBe(T.unheld)
    expect(find(s, testid('join-net')).map((n) => n.props['data-state'])).toEqual([undefined])
    expect(find(s, (n) => n.type === Progress)[0].props.step).toBeNull()
    expect(find(s, testid('join-again'))[0].props.href).toBe(`#${joinRoute(CHAIN, SAFE, 'review')}`)
  })

  it('grants from the hold, once while it runs; /sending shows it on its way; a failure says why, and only a hold starts it again', async () => {
    vi.stubGlobal('location', { hash: '' })
    let fail!: (e: Error) => void
    const grant = vi.fn((_env: unknown, _chain: number, _safe: unknown, step: (label: string) => void) => {
      step('Granting payment rights for this Safe')
      return new Promise<void>((_, reject) => (fail = reject))
    })
    const hold = () => (find(withGrant(joinRoute(CHAIN, SAFE, 'review'), grant), (n) => n.type === HoldButton)[0].props.onDone as () => void)()
    hold()
    expect(grant).toHaveBeenCalledTimes(1)
    expect(grant.mock.calls[0].slice(1, 3)).toEqual([CHAIN, SAFE])
    expect(location.hash).toBe(joinRoute(CHAIN, SAFE, 'sending'))
    hold()
    expect(grant).toHaveBeenCalledTimes(1)
    // the screen follows the hold's grant, its step as it was: no grant of its own, no Try again
    now.effects = true
    const s = withGrant(joinRoute(CHAIN, SAFE, 'sending'), grant)
    // one network: no word of one transaction per network
    expect(find(s, testid('join-sending'))).toHaveLength(0)
    expect(text(s)).not.toContain(T.oneEach)
    expect(find(s, testid('join-net')).map((n) => n.props['data-state'])).toEqual(['sent'])
    expect(find(s, testid('join-again'))).toHaveLength(0)
    expect(now.set).toContainEqual({ label: 'Granting payment rights for this Safe', done: undefined, total: undefined })
    expect(grant).toHaveBeenCalledTimes(1)
    fail(new Error('The relayer refused the grant.'))
    await vi.waitFor(() => expect(now.set).toContain('The relayer refused the grant.'))
    // opened again after it failed: still none of its own
    withGrant(joinRoute(CHAIN, SAFE, 'sending'), grant)
    await Promise.resolve()
    expect(grant).toHaveBeenCalledTimes(1)
    hold()
    expect(grant).toHaveBeenCalledTimes(2)
    fail(new Error('Again.'))
    vi.unstubAllGlobals()
  })

  it('ends with no count of what waits until the wallet counts it', () => {
    const done = walletScreen(joinRoute(CHAIN, SAFE, 'done'))
    expect(find(done, testid('join-waits'))).toHaveLength(0)
    expect(find(done, testid('join-open'))).toHaveLength(1)
  })

  it('ends with what waits for your signature as the wallet counts it (its port’s waits)', async () => {
    const asked: unknown[] = []
    const counting: JoinPort = { ...port, waits: async (_env, chain, safe) => (asked.push([chain, safe]), 1) }
    now.effects = true
    expand(JoinPage({ p: joinRoute(CHAIN, SAFE, 'done').split('/').filter(Boolean), owner: OWNER, port: counting }))
    await Promise.resolve()
    expect(asked).toEqual([[CHAIN, SAFE]])
    expect(now.set).toEqual([1])
    now.effects = false
    now.own = 1
    const done = expand(JoinPage({ p: joinRoute(CHAIN, SAFE, 'done').split('/').filter(Boolean), owner: OWNER, port: counting })) as Node
    expect(text(find(done, testid('join-waits'))[0])).toBe('1 transaction waits for your signature.')
  })
})

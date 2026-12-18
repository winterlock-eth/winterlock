// Adding a Safe (screens/join.tsx; design/components.css, 55): the switcher's "Add a Safe", the Safes
// you sign for and by address, the Safe and its step bar, its name marked missing as you go on
// without one (Q243), as a rename in the switcher marks it, this browser's key for it in plain words,
// the review, sending and end, the ask, the words, the design copy's rules and the play states.
// Nothing here renders preact: the hooks are a first render's, so the screens are called as
// functions and their trees walked, the components with effects kept as nodes.

import { readFileSync } from 'node:fs'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { TEXTS as MENU } from '../src/lib/account-menu'
import { page } from '../src/play/catalog'
import { JOIN_SAMPLE, JOIN_STATES } from '../src/play/states-join'
import { STATES } from '../src/play/states'
import { CHAIN, NOT_LISTED, OWNER, SAFE } from '../src/play/world'
import { KEY_TIPS } from '../src/screens/key-terms'
import { JOIN_TEXTS, type JoinPort, JoinPage, joinRoute } from '../src/screens/join'
import { SafeCheck } from '../src/screens/safe-check'
import { RenameForm, Who } from '../src/screens/switcher'
import { AddrBlocks, AddrPic, Chevron, Glyph, HoldButton, NetworkMark, NetworkMarks, Progress, Screen, ScreenFoot, ShortAddr, Term } from '../src/ui'

// `now`: the Safe's check as read, the name as typed and its field marked missing, in place of a
// first render's; `set`, what the screen set since; `effects`, whether effects run as rendered
const now = vi.hoisted(() => ({ check: undefined as unknown, own: undefined as unknown, name: undefined as string | undefined, missing: undefined as boolean | undefined, set: [] as unknown[], effects: false }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const first = typeof v === 'function' ? (v as () => unknown)() : v
    const shown = now.check && (first as { kind?: string } | null)?.kind === 'reading' ? now.check : now.name !== undefined && first === '' ? now.name : now.missing !== undefined && first === false ? now.missing : now.own !== undefined && first === undefined ? now.own : first
    return [shown, (x: unknown) => now.set.push(x)]
  },
  useEffect: (f: () => void) => {
    if (now.effects) f()
  },
  useRef: (v: unknown) => ({ current: v }),
}))
afterEach(() => {
  now.check = undefined
  now.own = undefined
  now.name = undefined
  now.missing = undefined
  now.set = []
  now.effects = false
})
vi.mock('../src/app', async (orig) => ({ ...(await orig<typeof import('../src/app')>()), useApp: () => ({ env: { db: {} } }) }))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const KEPT = new Set<unknown>([Screen, ScreenFoot, HoldButton, NetworkMark, NetworkMarks, Progress, Term, SafeCheck, AddrBlocks, AddrPic, Who, ShortAddr, Glyph, Chevron])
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
  it('lists the Safes you sign for, each with its networks and threshold, then one by address or by its code', () => {
    const s = screenOf('/join')
    expect(s.type).toBe(Screen)
    expect(s.props.title).toBe('Add a Safe')
    expect(find(s, (n) => n.props.class === 'join__head').map(text)).toEqual(['Safes you sign for', 'Add by address'])
    const rows = find(s, testid('join-found'))
    expect(rows.map((r) => r.props['data-safe'])).toEqual(JOIN_SAMPLE.found.map((f) => f.safe))
    expect(rows.map((r) => r.props.href)).toEqual(JOIN_SAMPLE.found.map((f) => `#${joinRoute(f.chain, f.safe)}`))
    expect(find(s, testid('join-found-threshold')).map(text)).toEqual(['2 of 3', '3 of 3'])
    expect(find(s, (n) => n.type === Who).map((n) => (n.props.lines as { chains: number[] }).chains)).toEqual([[CHAIN, 84532], [CHAIN]])
    expect(find(s, testid('join-safe-input'))).toHaveLength(1)
    expect(find(s, testid('join-scan'))[0].props.href).toBe('#/join/scan')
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

  it('shows the Safe’s address, networks and its check; the name and Use this Safe here wait for the check', () => {
    const s = screenOf(joinRoute(CHAIN, SAFE))
    expect(s.props.title).toBe('Safe')
    expect(find(s, (n) => n.type === AddrBlocks)[0].props.value).toBe(SAFE)
    expect(text(find(s, testid('join-on'))[0])).toBe('On Sepolia and Base Sepolia')
    expect(find(s, testid('join-name'))).toHaveLength(0)
    const check = find(s, (n) => n.type === SafeCheck)[0]
    expect(check.props).toMatchObject({ chain: CHAIN, safe: SAFE, you: OWNER, modulesSaid: false })
    const use = find(s, testid('join-use'))[0]
    expect(text(use)).toBe('Use this Safe here')
    expect(use.props.disabled).toBe(true)
    expect(use.props['aria-describedby']).toBeUndefined()
  })

  it('once the check has read, asks for a name over it; Use this Safe here, enabled, marks it missing when tapped without one (Q243)', () => {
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
    expect([use.type, text(use), use.props.disabled]).toEqual(['button', 'Use this Safe here', false])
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
    version: ['Can’t add: this Safe is older than Safe\u00a01.4.', 'It’s older than Safe 1.4. There, your approval of a payment could be passed off as your signature on a message. To use Winterlock, move the funds to a newer Safe.'],
  }

  it('keeps “Safe 1.4.” together, so “1.4.” never wraps alone at 320 px', () => {
    expect(T.refused.version[0]).toBe('Can’t add: this Safe is older than Safe\u00a01.4.')
  })

  it('says why once the check has read, above it, with no name, step bar or way on', () => {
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
      'join-find',
      'join-scan',
      'join-name-empty',
      'join-name-missing',
      'join-name-filled',
      'join-key',
      'join-review',
      'join-sending',
      'join-done',
      'join-home',
      'join-switched',
      'join-not-signer',
      'join-ask',
      'join-refused',
      'join-refused-guard',
      'join-refused-handler',
      'join-refused-version',
    ])
    for (const s of JOIN_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
    expect(JOIN_STATES.find((s) => s.id === 'join-key')!.route).toBe(joinRoute(CHAIN, SAFE, 'key'))
    expect(JOIN_STATES.find((s) => s.id === 'join-ask')!.route).toBe(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask'))
    expect(JOIN_STATES.find((s) => s.id === 'join-refused')!.route).toBe(joinRoute(CHAIN, SAFE, 'refused'))
    expect(JOIN_STATES.find((s) => s.id === 'join-refused-guard')!.route).toBe(joinRoute(CHAIN, SAFE, 'refused/guard'))
  })
})

describe('the wallet’s port (screens/wallet-team.tsx)', () => {
  // the wallet's port: it finds, reads and grants; no fixed answers and no camera
  const port: JoinPort = { chain: CHAIN, find: async () => [], read: async () => ({ signer: true, kinds: {} }), grant: async () => {} }
  const walletScreen = (route: string) => expand(JoinPage({ p: route.split('/').filter(Boolean), owner: OWNER, port })) as Node
  const KINDS = { [OWNER.toLowerCase()]: { kind: 'winterlock' as const } }

  it('looks for the Safes you sign for while the port asks, with no Scan a QR code', () => {
    const s = walletScreen('/join')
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

  it('sends through its grant, and ends with no count of what waits until the wallet counts it', () => {
    const sending = JoinPage({ p: joinRoute(CHAIN, SAFE, 'sending').split('/').filter(Boolean), owner: OWNER, port }) as Node
    expect((sending.type as (p: unknown) => Node)(sending.props).props.grant).toBe(port.grant)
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

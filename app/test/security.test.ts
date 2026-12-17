// Security, from the screen bar's menu (screens/security.tsx; design/components.css, 54): the menu's
// entry, the list's groups and rows, the wallet's This browser alone, the routes of every change and
// its steps, the review's networks and fees, the words typed in, the words used, the design copy's
// rules, and the play states. Nothing here renders preact: the hooks are a first render's, so the
// screens are called as functions and their trees walked, the components with effects kept as nodes.

import { readFileSync } from 'node:fs'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { SECURITY_STATES } from '../src/play/states-security'
import { STATES } from '../src/play/states'
import { FLOWS, SAMPLES, SECURITY_TEXTS, SecurityPage, WordEntry, feeTotal, flowRoute, securityGroups, typedWords } from '../src/screens/security'
import { BAR_TEXTS, HoldButton, NetworkMark, Progress, Qr, Screen, ScreenFoot, barActions } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
}))
vi.mock('../src/wallet-context', () => ({ useWallet: () => ({ env: { db: {} } }) }))
vi.mock('../src/lib/vault', async (orig) => ({
  ...(await orig<typeof import('../src/lib/vault')>()),
  vaultView: () => ({ status: 'unlocked', plain: false }),
}))

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const KEPT = new Set<unknown>([Screen, ScreenFoot, HoldButton, NetworkMark, Progress, Qr])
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
const screenOf = (route: string) => expand(SecurityPage({ p: route.split('/').filter(Boolean) })) as Node

describe('the bar’s menu', () => {
  it('has Security after Settings while there is a key to lock; not locked, nor over a site’s request', () => {
    const words = (p: Parameters<typeof barActions>[0]) => barActions(p).map((k) => BAR_TEXTS[k])
    expect(words({ unlocked: true, request: false })).toEqual(['Settings', 'Security', 'Lock now', 'Feedback'])
    expect(words({ unlocked: false, request: false })).toEqual(['Settings', 'Feedback'])
    expect(words({ unlocked: true, request: true })).toEqual(['Feedback'])
  })

  it('opens #/security, in the catalog and in the wallet', () => {
    const ui = readFileSync(new URL('../src/ui.tsx', import.meta.url), 'utf8')
    expect(ui).toContain("security: { label: BAR_TEXTS.security, href: '#/security'")
    const shown = page('/security/add/review', null) as Node
    expect(shown.type).toBe(SecurityPage)
    expect(shown.props.p).toEqual(['security', 'add', 'review'])
    // the wallet routes /security and under it to Security, This browser alone, before its own routes
    const wallet = readFileSync(new URL('../src/wallet.tsx', import.meta.url), 'utf8')
    expect(wallet).toMatch(/if \(mode === 'ordinary' && \(path === '\/security' \|\| path\.startsWith\('\/security\/'\)\)\) return <Security path=\{path\} \/>\n {2}if \(mode === 'ordinary'\) return <BrowserWallet/)
  })
})

describe('the Security list', () => {
  const lock = () => {}
  const ids = (live: boolean, sample = SAMPLES.a) => securityGroups({ live, autoLock: 10, sample, lock }).map((g) => [g.id, g.rows.map((r) => r.id)])

  it('in the wallet: This browser alone, Lock now, Lock automatically, Change your password', () => {
    expect(ids(true)).toEqual([['browser', ['lock', 'auto-lock', 'password']]])
    const [g] = securityGroups({ live: true, autoLock: 60, sample: SAMPLES.a, lock })
    expect(g.rows.map((r) => [r.title, r.meta, r.href ?? 'run'])).toEqual([
      ['Lock now', 'Nothing signs until you unlock it.', 'run'],
      ['Lock automatically', 'After 1 hour without use', '/security/lock'],
      ['Change your password', 'It encrypts the keys kept in this browser.', '/security/password'],
    ])
    expect(g.rows[0].run).toBe(lock)
  })

  it('in the catalog, four groups in order; a 12-word wallet without a guardian', () => {
    expect(ids(false)).toEqual([
      ['browser', ['lock', 'auto-lock', 'password']],
      ['words', ['check', 'switch24']],
      ['devices', ['key', 'move', 'add', 'remove']],
      ['recovery', ['guardian', 'reset']],
    ])
    const rows = securityGroups({ live: false, autoLock: 0, sample: SAMPLES.a, lock }).flatMap((g) => g.rows)
    const row = (id: string) => rows.find((r) => r.id === id)!
    expect(row('auto-lock').meta).toBe('Only when the browser closes')
    expect(row('switch24')).toMatchObject({ title: 'Switch to 24 words', href: '/security/words24' })
    expect(row('guardian')).toMatchObject({ meta: SECURITY_TEXTS.guardianNone, href: '/security/guardian' })
    // no guardian, no reset: the row says so and opens nothing
    expect(row('reset').meta).toBe('Possible once you have a guardian.')
    expect([row('reset').href, row('reset').run]).toEqual([undefined, undefined])
    expect(row('remove').meta).toBe('Pixel 8 and Old laptop pay now.')
    expect(row('key').meta).toBe('It pays for your wallet on Ethereum, Arbitrum One and Base.')
  })

  it('a 24-word wallet with Anna as guardian: no switch; Guardian and Reset open', () => {
    expect(ids(false, SAMPLES.b)[1]).toEqual(['words', ['check']])
    const rows = securityGroups({ live: false, autoLock: 10, sample: SAMPLES.b, lock }).flatMap((g) => g.rows)
    expect(rows.find((r) => r.id === 'check')).toMatchObject({ meta: 'Type your 24 words to check they still manage your wallet.', href: '/security/24/check-words' })
    expect(rows.find((r) => r.id === 'guardian')).toMatchObject({ meta: 'Anna can reset your wallet if you lose your words.', href: '/security/24/unguard' })
    expect(rows.find((r) => r.id === 'reset')).toMatchObject({ href: '/security/24/reset' })
  })

  it('draws the groups under their headings, links with a chevron, Lock now a button', () => {
    const s = screenOf('/security')
    expect(s.type).toBe(Screen)
    expect(s.props).toMatchObject({ title: 'Security', back: '/', testid: 'security' })
    const groups = find(s, testid('security-group'))
    expect(groups.map((g) => [g.props['data-group'], text(find(g, (n) => n.props.class === 'security__head')[0])])).toEqual([
      ['browser', 'This browser'],
      ['words', 'Recovery words'],
      ['devices', 'Devices'],
      ['recovery', 'Recovery'],
    ])
    const rows = find(s, testid('security-row'))
    expect(rows.find((r) => r.props['data-row'] === 'lock')!.type).toBe('button')
    expect(rows.find((r) => r.props['data-row'] === 'add')!.props.href).toBe('#/security/add')
    expect(rows.find((r) => r.props['data-row'] === 'reset')!.type).toBe('div')
    for (const r of rows.filter((x) => x.type === 'a')) expect(find(r, (n) => n.props.class === 'list-row__chevron')).toHaveLength(1)
  })
})

describe('the changes', () => {
  it('reads their routes, a sample’s base and a step, the first where none', () => {
    expect(flowRoute(['security', 'add'])).toEqual({ flow: 'add', step: 'pair' })
    expect(flowRoute(['security', 'words24', 'review'])).toEqual({ flow: 'words24', step: 'review' })
    expect(flowRoute(['security', '24', 'reset', 'ask'])).toEqual({ flow: 'reset', step: 'ask' })
    expect(flowRoute(['security', '24', 'unguard'])).toEqual({ flow: 'unguard', step: 'view' })
    expect(flowRoute(['security', 'add', 'ask'])).toBeNull()
    expect(flowRoute(['security', 'nothing'])).toBeNull()
  })

  it('each runs to its review, its networks and its end; danger where keys go', () => {
    for (const [id, f] of Object.entries(FLOWS)) {
      expect(f.steps.slice(-3), id).toEqual(['review', 'sending', 'done'])
      for (const s of f.bar) expect(f.steps, id).toContain(s)
    }
    expect(Object.keys(FLOWS).filter((id) => FLOWS[id].danger)).toEqual(['remove', 'unguard', 'reset'])
    // a device's removal acts where it pays, the others on every network
    expect(FLOWS.remove.nets).toEqual([1, 42161])
    expect(FLOWS.add.nets).toEqual([1, 42161, 8453])
  })

  it('reviews what changes, each network with its fee, the fee in all and who pays, how it is signed', () => {
    const s = screenOf('/security/remove/review')
    expect(s.props).toMatchObject({ title: 'Review', back: '/security/remove/words', data: { flow: 'remove', step: 'review' } })
    expect(text(find(s, testid('security-changes'))[0])).toBe('RemovesPixel 8’s payment keyIt can’t pay or sign for your wallet after this')
    expect(find(s, testid('security-fee')).map((n) => [n.type, n.props['data-chain'], text(n)])).toEqual([
      ['li', 1, 'Ethereum0.00042 ETH$1.35'],
      ['li', 42161, 'Arbitrum One0.000012 ETH$0.04'],
    ])
    expect(text(find(s, testid('security-fee-total'))[0])).toBe('Network fee0.000432 ETH · $1.39Paid from your wallet to the relayer')
    const hold = find(s, (n) => n.type === HoldButton)[0]
    expect(hold.props).toMatchObject({ label: 'Hold to remove Pixel 8', tone: 'danger', testid: 'security-hold' })
    expect(feeTotal([1, 42161, 8453])).toEqual({ micro: 441, cents: 142 })
  })

  it('sends one transaction per network, then ends with every network done', () => {
    const sending = screenOf('/security/add/sending')
    expect(find(sending, testid('security-net')).map((n) => [n.props['data-chain'], n.props['data-state']])).toEqual([
      [1, 'sent'],
      [42161, 'done'],
      [8453, 'done'],
    ])
    const done = screenOf('/security/words24/done')
    expect(done.props.title).toBe('Your wallet uses 24 words')
    expect(find(done, testid('security-net')).every((n) => n.props['data-state'] === 'done')).toBe(true)
    // the 12 words still create the wallet where it isn't yet: never said to stop working
    expect(text(find(done, testid('security-done-note'))[0])).toBe('Keep your 12 words too: on a network your wallet isn’t on yet, they still create it at this address.')
  })

  it('a step in the step bar has it; the end has none', () => {
    expect(screenOf('/security/add/words').props.steps).toEqual({ label: 'Add a device', steps: ['Connect the device', 'The device', 'Your words', 'Review'], at: 2 })
    expect(screenOf('/security/add/done').props.steps).toBeFalsy()
    expect(screenOf('/security/24/unguard').props.steps).toBeFalsy()
  })
})

describe('the words typed in', () => {
  it('counts the words, whatever the spaces and the case', () => {
    expect(typedWords('  Basket\nlunar   garden ')).toEqual(['basket', 'lunar', 'garden'])
    expect(typedWords('')).toEqual([])
    const field = expand(WordEntry({ count: 12, value: 'basket lunar garden', onInput: () => {} })) as Node
    const area = find(field, testid('word-entry'))[0]
    expect(area.type).toBe('textarea')
    expect(area.props.class).toBe('input input--mono')
    expect(area.props.spellcheck).toBe(false)
    expect(text(find(field, testid('word-count'))[0])).toBe('3 of 12 words')
  })

  it('Check my words: typed, then they match or don’t; nothing shows them back', () => {
    expect(screenOf('/security/check-words').props).toMatchObject({ title: 'Check my words', data: { result: '' } })
    expect(screenOf('/security/check-words/match').props.title).toBe('Your words match')
    expect(screenOf('/security/check-words/differ').props.title).toBe('Your words don’t match')
  })
})

describe('the words', () => {
  const all = JSON.stringify([SECURITY_TEXTS, FLOWS, SECURITY_STATES.map((s) => s.label)], (_, v) => (typeof v === 'function' ? v.toString() : v))
  it('never “Show my words”, “coming soon”, an owner or a swap; a key is never a signer', () => {
    expect(all).not.toMatch(/show my words|coming soon|\bowners?\b|\bswap/i)
    expect(all).not.toMatch(/\bsigners?\b/i)
  })
})

describe('the design copy', () => {
  const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  it('has the list’s groups and heading, and a row led by a network’s logo', () => {
    for (const s of ['.security', '.security__group', '.security__head', '.security__group > .list', '.list-row:has(> .net-logo)']) expect(CSS, s).toContain(`\n${s} {`)
  })
})

describe('the play states', () => {
  it('are on the play page, each id once, each route a Security screen', () => {
    for (const s of SECURITY_STATES) expect(STATES).toContain(s)
    const ids = STATES.map((s) => s.id)
    expect(new Set(ids).size).toBe(ids.length)
    for (const s of SECURITY_STATES) {
      expect(s.route.startsWith('/security'), s.id).toBe(true)
      const p = s.route.split('/').filter(Boolean)
      const r = flowRoute(p)
      if (r) expect(s.id).toBe(`security-${r.flow}-${r.step}`)
    }
    // every change's every step has a state
    for (const [id, f] of Object.entries(FLOWS)) for (const st of f.steps) expect(ids, `${id} ${st}`).toContain(`security-${id}-${st}`)
  })
})

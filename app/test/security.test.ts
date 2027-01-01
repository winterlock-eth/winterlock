// Security, from the screen bar's menu (screens/security.tsx; design/components.css, 54): the menu's
// entry, the list's groups and rows, the wallet's This browser alone, the routes of every change and
// its steps, the review's networks and fees, the words typed in, the words used, the design copy's
// rules, and the play states. Nothing here renders preact: the hooks are a first render's, so the
// screens are called as functions and their trees walked, the components with effects kept as nodes.

import { readFileSync } from 'node:fs'
import { h } from 'preact'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { SECURITY_STATES } from '../src/play/states-security'
import { STATES } from '../src/play/states'
import { KEY_TIPS, keyTerms } from '../src/screens/key-terms'
import { CHANGE_WORDS_TEXTS, ChangeDone, ChangeStart, ownDone, ownSendable } from '../src/screens/change-words'
import { AddDeviceView, JOIN_TEXTS, JoinView, SAMPLE_CODE, SAMPLE_JOIN } from '../src/screens/device-join'
import { DEVICE_TEXTS, DevicesView, RemoveView, SAMPLE_DEVICES } from '../src/screens/devices'
import { NO_WORDS } from '../src/lib/flat-owner'
import { WORDS_CHANGE_REFUSED, WORDS_UNREAD, type WordsNetwork, type WordsRead, handedOn } from '../src/lib/flat-words'
import { clockTime } from '../src/lib/flat-refusals'
import { FLOWS, LockPanel, ONETIME_PAYMENTS, SAMPLES, SECURITY_TEXTS, SecurityPage, WordEntry, codeBlocks, feeTotal, flowRoute, securityGroups, typedWords } from '../src/screens/security'
import { BAR_TEXTS, HoldButton, NetworkMark, Progress, Qr, Screen, ScreenFoot, Term, barActions } from '../src/ui'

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
const KEPT = new Set<unknown>([Screen, ScreenFoot, HoldButton, NetworkMark, Progress, Qr, Term])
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
    // the wallet routes /security and under it to Security, This browser alone, before its own
    // routes, in its one screen across routes, so a connected site stays connected (browser-wallet.tsx)
    const wallet = readFileSync(new URL('../src/screens/browser-wallet.tsx', import.meta.url), 'utf8')
    expect(wallet).toContain("const security = path === '/security' || path.startsWith('/security/')")
    expect(wallet).toContain(`  if (intro) return <Intro kind={intro} />
  if (path === CHANGE_WORDS) return withAlerts(<ChangeWords />)
  if (/^\\/security\\/devices(\\/|$)/.test(path)) return withAlerts(<Devices path={path} />)
  if (security) return withAlerts(<Security path={path} />)
`)
  })
})

describe('the Security list', () => {
  const lock = () => {}
  const ids = (live: boolean, sample = SAMPLES.a) => securityGroups({ live, autoLock: 10, sample, lock }).map((g) => [g.id, g.rows.map((r) => r.id)])

  it('in the wallet: This browser alone, then with a wallet its words and its devices', () => {
    expect(ids(true)).toEqual([['browser', ['lock', 'auto-lock', 'password']]])
    const [g] = securityGroups({ live: true, autoLock: 60, sample: SAMPLES.a, lock })
    expect(g.rows.map((r) => [r.title, r.meta, r.href ?? 'run'])).toEqual([
      ['Lock now', 'Nothing signs until you unlock it.', 'run'],
      ['Lock automatically', 'After 1 hour without use', '/security/lock'],
      ['Change your password', 'It encrypts the keys kept in this browser.', '/security/password'],
    ])
    // once it has a wallet, the change of its words and the devices that pay from it
    const made = (unfinished = false) => securityGroups({ live: true, wallet: true, unfinished, autoLock: 60, sample: SAMPLES.a, lock })
    expect(made().map((g) => [g.id, g.rows.map((r) => r.href)])).toEqual([
      ['browser', [undefined, '/security/lock', '/security/password']], ['words', ['/security/change-words']], ['devices', ['/security/devices']],
    ])
    expect(made()[1].rows[0].meta).toBe('If someone may have seen them, or to go from 12 to 24.')
    expect(made(true)[1].rows[0].meta).toContain('Not finished')
    expect(g.rows[0].run).toBe(lock)
  })

  it('in the catalog, four groups in order; a 12-word wallet without a guardian', () => {
    expect(ids(false)).toEqual([
      ['browser', ['lock', 'auto-lock', 'password']],
      ['words', ['check', 'switch24']],
      ['devices', ['key', 'onetime', 'move', 'add', 'remove']],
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
    // no one-time keys: off, and the row opens what they are and their setup
    expect(row('onetime')).toMatchObject({ title: 'One-time keys', meta: 'Off. Sign each payment with a key used only once.', href: '/security/onetime' })
  })

  it('a 24-word wallet with Anna as guardian: no switch; Guardian and Reset open', () => {
    expect(ids(false, SAMPLES.b)[1]).toEqual(['words', ['check']])
    const rows = securityGroups({ live: false, autoLock: 10, sample: SAMPLES.b, lock }).flatMap((g) => g.rows)
    expect(rows.find((r) => r.id === 'check')).toMatchObject({ meta: 'Type your 24 words to check they still manage your wallet.', href: '/security/24/check-words' })
    expect(rows.find((r) => r.id === 'guardian')).toMatchObject({ meta: 'Anna can reset your wallet if you lose your words.', href: '/security/24/unguard' })
    expect(rows.find((r) => r.id === 'reset')).toMatchObject({ href: '/security/24/reset' })
    // one-time keys running low on Ethereum: the row says so and opens what's left
    expect(rows.find((r) => r.id === 'onetime')).toMatchObject({ meta: 'Running low: 1 payment left on Ethereum.', href: '/security/24/onetime/left' })
  })

  it('says how many payments one-time keys have left: on each network, by network, or running low', () => {
    expect(SECURITY_TEXTS.onetimeMeta(null)).toBe('Off. Sign each payment with a key used only once.')
    expect(SECURITY_TEXTS.onetimeMeta({ 1: 2, 42161: 2, 8453: 2 })).toBe('2 payments left on each network.')
    expect(SECURITY_TEXTS.onetimeMeta({ 1: 2, 8453: 3 })).toBe('Payments left: 2 on Ethereum, 3 on Base.')
    expect(SECURITY_TEXTS.onetimeMeta({ 1: 1, 42161: 1, 8453: 2 })).toBe('Running low: 1 payment left on Ethereum and Arbitrum One.')
    expect(SECURITY_TEXTS.onetimeMeta({ 1: 0, 8453: 2 })).toBe('Running low: 0 payments left on Ethereum.')
    expect(ONETIME_PAYMENTS).toBe(2)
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
    expect(FLOWS.onetime).toMatchObject({ steps: ['start', 'words', 'review', 'sending', 'done'], bar: [], nets: [1, 42161, 8453] })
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

  it('reviews one-time keys with each network’s fee, paid by the relayer', () => {
    const s = screenOf('/security/onetime/review')
    expect(s.props).toMatchObject({ title: 'Review', back: '/security/onetime/words' })
    expect(text(find(s, testid('security-changes'))[0])).toBe('AddsOne-time keys for your next 2 paymentsOn each network below, kept in this browser only')
    expect(find(s, testid('security-fee')).map((n) => n.props['data-chain'])).toEqual([1, 42161, 8453])
    expect(text(find(s, testid('security-fee-total'))[0])).toBe('Network fee0.000441 ETH · $1.42Paid by the relayer: nothing leaves your wallet')
    expect(find(s, (n) => n.type === HoldButton)[0].props).toMatchObject({ label: 'Hold to set up one-time keys', tone: undefined })
    // approved with the words, as every change the manager key makes
    expect(screenOf('/security/onetime/words').props.title).toBe('Your 12 words')
    const done = screenOf('/security/onetime/done')
    expect(done.props.title).toBe('One-time keys are on')
    expect(text(find(done, testid('security-done'))[0])).toBe('This browser signs your next 2 payments on each network with them. After those, it signs with its payment key again.')
  })

  it('explains one-time keys before their setup: what they are, what they add, where they stay', () => {
    const s = screenOf('/security/onetime')
    expect(s.props).toMatchObject({ title: 'One-time keys', back: '/security', data: { flow: 'onetime', step: 'start' } })
    expect(s.props.steps).toBeFalsy()
    const lead = find(s, testid('security-onetime-lead'))[0]
    expect(text(lead)).toBe('A one-time key signs a single payment, then never again. With them, this browser signs your next 2 payments on each network, in place of its payment key.')
    // the term's tip, the glossary's word for word
    expect(find(lead, (n) => n.type === Term)[0].props.tip).toBe('A hash-based key that signs only once (WOTS). Winterlock can sign a payment with a fresh one from a key tree, and tracks those used.')
    expect(text(find(s, testid('security-onetime-adds'))[0])).toBe('What they add: a wider safety margin than the payment key, and keys that can approve only those payments, never a message.')
    const keep = find(s, testid('security-onetime-keep'))[0]
    expect(keep.props.class).toBe('note note--pending')
    expect(text(keep)).toContain('Never copy its data or restore it from a backup')
    const go = find(s, testid('security-next'))[0]
    expect([go.props.href, text(go)]).toEqual(['#/security/onetime/words', 'Set up one-time keys'])
  })

  it('shows what one-time keys have left, a row a network, pending where they run low', () => {
    const s = screenOf('/security/24/onetime/left')
    expect(s.props).toMatchObject({ title: 'One-time keys', back: '/security/24', testid: 'security-onetime', data: { low: '1' } })
    expect(find(s, testid('security-net')).map((n) => [n.props['data-chain'], n.props['data-left'], n.props['data-state'], text(n)])).toEqual([
      [1, 1, 'low', 'Ethereum1 left'],
      [42161, 2, 'left', 'Arbitrum One2 left'],
      [8453, 2, 'left', 'Base2 left'],
    ])
    expect(find(s, (n) => n.props.class === 'state-mark state-mark--pending')).toHaveLength(1)
    expect(text(find(s, testid('security-onetime-low'))[0])).toBe('Running low on Ethereum. After the last one, payments there use this browser’s payment key, as before.')
    // none set up: the explainer, not what's left
    expect(screenOf('/security/onetime/left').props.title).toBe('Security')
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

describe('Settings’ Password and lock', () => {
  it('has This browser’s rows, as in Security, their screens going back to Settings', () => {
    const panel = expand(LockPanel()) as Node
    expect(panel.props).toMatchObject({ class: 'panel', 'data-testid': 'lock-panel' })
    expect(text(find(panel, (n) => n.props.class === 'panel__title')[0])).toBe('Password and lock')
    const rows = find(panel, testid('security-row'))
    expect(rows.map((r) => [r.props['data-row'], r.type, r.props.href])).toEqual([
      ['lock', 'button', undefined],
      ['auto-lock', 'a', '#/settings/lock'],
      ['password', 'a', '#/settings/password'],
    ])
    expect(screenOf('/settings/lock').props).toMatchObject({ title: 'Lock automatically', back: '/settings', testid: 'security-auto-lock' })
    expect(screenOf('/settings/password').props).toMatchObject({ title: 'Change your password', back: '/settings', testid: 'security-password' })
    expect(screenOf('/security/lock').props.back).toBe('/security')
    for (const route of ['/settings/lock', '/settings/password']) expect((page(route, null) as Node).type, route).toBe(SecurityPage)
    const settings = readFileSync(new URL('../src/screens/settings.tsx', import.meta.url), 'utf8')
    expect(settings).toContain('<LockPanel />')
    expect(settings).not.toContain('LockSettings')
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

describe('the keys’ words with a tip (Q208)', () => {
  /** a screen's terms, each its label and its tip */
  const terms = (s: unknown) => find(s, (n) => n.type === Term).map((n) => [text(n), n.props.tip])
  const labels = (route: string) => terms(screenOf(route)).map(([l]) => l)

  it('takes the glossary’s tips word for word', () => {
    expect(KEY_TIPS).toEqual({
      manager: 'The key that decides which devices can sign for your Winterlock signer. It comes from your recovery words and signs no payment itself.',
      payment: 'A key a device makes for itself, never from your words. It signs for one Safe; your manager key adds or removes it.',
      onetime: 'A hash-based key that signs only once (WOTS). Winterlock can sign a payment with a fresh one from a key tree, and tracks those used.',
    })
  })

  it('tips each key at its first mention on a screen alone, whatever its case or number', () => {
    const tip = keyTerms()
    const a = tip('Manager key: your manager key adds payment keys.') as unknown[]
    expect(a.filter((x) => isNode(x)).map((x) => [text(x), (x as Node).props.tip])).toEqual([
      ['Manager key', KEY_TIPS.manager],
      ['payment keys', KEY_TIPS.payment],
    ])
    expect(text(a)).toBe('Manager key: your manager key adds payment keys.')
    // the same screen's next sentence: tipped already, words alone
    expect(tip('A payment key and one-time keys.')).toEqual(['A ', 'payment key', ' and ', expect.objectContaining({ type: Term }), '.'])
    expect(tip('Nothing to tip.')).toBe('Nothing to tip.')
  })

  it('tips the manager key where Switch to 24 words starts (security-words24-start), the term Max asked about', () => {
    expect(terms(screenOf('/security/words24'))).toEqual([['manager key', KEY_TIPS.manager]])
  })

  it('tips every screen that names a key, once a key', () => {
    expect(labels('/security/check-words')).toEqual(['manager key'])
    expect(labels('/security/check-words/match')).toEqual(['manager key'])
    expect(labels('/security/check-words/differ')).toEqual(['manager key'])
    expect(labels('/security/key')).toEqual(['manager key', 'leanSphincs-f'])
    expect(labels('/security/onetime')).toEqual(['one-time key', 'payment key'])
    expect(labels('/security/24/onetime/left')).toEqual(['one-time keys', 'payment key'])
    expect(labels('/security/add/device')).toEqual(['Payment key'])
    expect(labels('/security/move/review')).toEqual(['payment key'])
    expect(labels('/security/words24/review')).toEqual(['Manager key'])
    expect(labels('/security/onetime/review')).toEqual(['One-time keys'])
    expect(labels('/security/24/reset')).toEqual(['manager key', 'payment key'])
    expect(labels('/security/24/reset/review')).toEqual(['manager key', 'payment keys'])
    expect(labels('/security/onetime/done')).toEqual(['payment key'])
    expect(labels('/security/move/done')).toEqual(['payment key'])
  })

  it('tips nothing in the list, whose rows are links', () => {
    expect(terms(screenOf('/security'))).toEqual([])
  })
})

describe('the code to compare (Q208)', () => {
  it('shows the code both devices show in a box of its own, labelled, in blocks of four', () => {
    for (const flow of ['add', 'move']) {
      const s = screenOf(`/security/${flow}/device`)
      expect(text(find(s, (n) => n.type === 'p')[0])).toBe('It answered. Check that it shows the same code.')
      const box = find(s, testid('security-code'))[0]
      expect(box.props.class).toBe('pair-code')
      expect(box.props['data-code']).toBe('41726390')
      expect(text(find(box, (n) => n.props.class === 'pair-code__label')[0])).toBe('The code on both devices')
      expect(find(box, (n) => n.props.class === 'pair-code__block').map(text)).toEqual(['4172', '6390'])
      expect(text(find(s, testid('security-next'))[0])).toBe('It shows the same code')
    }
    expect(codeBlocks('7Q4MK2XD9F3B')).toEqual(['7Q4M', 'K2XD', '9F3B'])
  })
})

describe('the words', () => {
  const all = JSON.stringify([SECURITY_TEXTS, FLOWS, SECURITY_STATES.map((s) => s.label)], (_, v) => (typeof v === 'function' ? v.toString() : v))
  it('never “Show my words”, “coming soon”, an owner or a swap; a key is never a signer', () => {
    expect(all).not.toMatch(/show my words|coming soon|\bowners?\b|\bswap/i)
    expect(all).not.toMatch(/\bsigners?\b/i)
  })
})

describe('devices that pay', () => {
  const rows = (read = SAMPLE_DEVICES) => find(expand(DevicesView({ read })), testid('security-row')).map((r) => [r.props.href, text(r)])
  const facts = (block: string, read = SAMPLE_DEVICES) => {
    const screen = expand(DevicesView({ read, block })) as Node
    return [screen.props.title, ...find(screen, (n) => n.type === 'dd').map(text)]
  }

  it('each with its date, this browser named, and one whose removal isn’t finished told apart', () => {
    expect(rows()).toEqual([
      ['#/security/devices/0', 'This browserAdded 11 Dec 2026.'],
      ['#/security/devices/1', 'Another deviceAdded 15 Dec 2026.'],
      ['#/security/devices/2', `Another device${DEVICE_TEXTS.undated} ${DEVICE_TEXTS.sharedOnly}`],
    ])
    expect(find(expand(DevicesView({ read: SAMPLE_DEVICES })), testid('device-gone'))).toHaveLength(0)
    expect(rows({ ...SAMPLE_DEVICES, holder: 'phone' })[0][1]).toContain('Your phone')
  })

  it('one on its own: what it pays from, its network, its key type and check code', () => {
    const [mine, other, half] = SAMPLE_DEVICES.devices
    expect(facts('0')).toEqual(['This browser', 'Your wallet', 'Sepolia', '11 Dec 2026', 'leanSPHINCS:160-v1', mine.code + DEVICE_TEXTS.codeNote])
    expect(facts('1')).toEqual(['Another device', 'Your wallet and 1 shared Safe', 'Sepolia', '15 Dec 2026', 'leanSPHINCS:160-v1', other.code + DEVICE_TEXTS.codeNote])
    expect(facts('2')).toEqual(['Another device', `1 shared Safe${DEVICE_TEXTS.sharedOnly}`, 'Sepolia', DEVICE_TEXTS.undated, 'leanSPHINCS:160-v1', half.code + DEVICE_TEXTS.codeNote])
    expect(find(expand(DevicesView({ read: SAMPLE_DEVICES, block: '7' })), testid('device-missing'))).toHaveLength(1)
  })

  it('says who else has a key in the wallet, on the list and after a change of words', () => {
    const { chain } = SAMPLE_DEVICES
    const notes = (screen: unknown) => [...find(expand(screen as Node), testid('keys-unknown')), ...find(expand(screen as Node), testid('keys-changed')), ...find(expand(screen as Node), testid('keys-guardian'))].map(text)
    const list = (others: typeof SAMPLE_DEVICES.others) => notes(DevicesView({ read: { ...SAMPLE_DEVICES, others } }))
    expect(list({ guardian: false, unknown: 0 })).toEqual([])
    expect(list({ guardian: true, unknown: 0 })).toEqual([DEVICE_TEXTS.guardian('Sepolia')])
    expect(list({ guardian: false, unknown: 1 })).toEqual([DEVICE_TEXTS.unknown(1, 'Sepolia')])
    expect(DEVICE_TEXTS.unknown(1, 'Sepolia')).toContain('has a key that')
    expect(list({ guardian: true, unknown: 2 })[0]).toContain('has 2 keys that')
    expect(list({ guardian: false, unknown: 0, changed: true })).toEqual([DEVICE_TEXTS.changed('Sepolia')])
    const done = (guardian: boolean, unknown: number) => ChangeDone({ networks: [{ chain, state: 'new', others: { guardian, unknown } }, { chain: 84532, state: 'new', others: { guardian: false, unknown: 0 } }], first: true })
    expect(notes(done(false, 0))).toEqual([])
    expect(notes(done(true, 1))).toEqual([DEVICE_TEXTS.unknown(1, 'Sepolia'), DEVICE_TEXTS.guardian('Sepolia')])
    expect(find(expand(done(false, 0)), testid('words-check-devices'))[0].props.href).toBe('#/security/devices')
    // a network whose keys couldn't be read after the change isn't passed over
    const blind = ChangeDone({ networks: [{ chain, state: 'new' }, { chain: 84532, state: 'new', others: { guardian: false, unknown: 0 } }], first: true })
    expect(text(find(expand(blind), testid('words-unchecked'))[0])).toBe(CHANGE_WORDS_TEXTS.unchecked('Sepolia'))
    expect(find(expand(done(false, 0)), testid('words-unchecked'))).toEqual([])
    // a key in one of the wallet's places that it never puts there
    const odd = { ...SAMPLE_DEVICES, devices: SAMPLE_DEVICES.devices.map((d, i) => i === 1 ? { ...d, keys: d.keys.map(k => ({ ...k, rights: 3 })) } : d) }
    expect(rows(odd).map(([, said]) => (said as string).includes(DEVICE_TEXTS.strange))).toEqual([false, true, false])
  })

  it('says when this browser isn’t one of them any more, and when none is left', () => {
    const [mine, ...others] = SAMPLE_DEVICES.devices
    const said = (devices: typeof others) => text(expand(DevicesView({ read: { ...SAMPLE_DEVICES, devices } })))
    expect(said(others)).toContain(DEVICE_TEXTS.gone('Sepolia'))
    expect(said([])).toContain(DEVICE_TEXTS.none('Sepolia'))
    // its key for the wallet's own Safe is gone, and one for a shared Safe isn't yet
    expect(said([{ ...mine, keys: others[1].keys }])).toContain(DEVICE_TEXTS.gone('Sepolia'))
  })

  it('any but this browser can be removed, and one half removed says that it goes on', () => {
    const link = (block: string) => find(expand(DevicesView({ read: SAMPLE_DEVICES, block })), testid('device-remove')).map(n => [n.props.href, text(n)])
    expect([link('0'), link('1'), link('2')]).toEqual([
      [], [['#/security/devices/1/remove', DEVICE_TEXTS.remove]], [['#/security/devices/2/remove', DEVICE_TEXTS.finish]],
    ])
  })

  it('a removal: what goes and where, who signs, and nothing sent before the hold', () => {
    const onRemove = vi.fn()
    const view = (p: Partial<Parameters<typeof RemoveView>[0]> = {}) => expand(RemoveView({ read: SAMPLE_DEVICES, block: '1', onRemove, ...p })) as Node
    const said = (p?: Parameters<typeof view>[0]) => find(view(p), (n) => n.type === 'dd').map(text)
    expect(said()).toEqual([
      `Its payment key for your wallet and for 1 shared Safe${DEVICE_TEXTS.after}`, 'Sepolia', '15 Dec 2026', SAMPLE_DEVICES.devices[1].code,
      'Paid by the relayer: nothing leaves your wallet', `${DEVICE_TEXTS.manager}With a deadline, and sent at once`,
    ])
    expect(said({ block: '2' })[0]).toBe(`Its keys for 1 shared Safe${DEVICE_TEXTS.after}`)
    expect(said({ read: { ...SAMPLE_DEVICES, holder: 'phone' } }).at(-1)).toContain('Your phone')
    // this browser's own opens as it does from the list
    expect(find(view({ block: '0' }), (n) => n.type === HoldButton)).toHaveLength(0)

    const act = { step: null, started: undefined, busy: false, error: null }
    const hold = (p?: Parameters<typeof view>[0]) => find(view(p), (n) => n.type === HoldButton)
    expect(hold()).toHaveLength(1)
    // on its way: no second hold, and no way back
    const busy = view({ act: { ...act, busy: true, step: { label: 'Removing the device' } } })
    expect([find(busy, (n) => n.type === HoldButton).length, busy.props.back]).toEqual([0, undefined])
    // stopped: it says why, and the hold goes on
    const stopped = { act: { ...act, error: 'Try again in a minute.' } }
    expect([text(view(stopped)).includes('Try again in a minute.'), hold(stopped).length]).toEqual([true, 1])
    expect(text(view({ done: true }))).toContain('It can’t pay or sign for your wallet on Sepolia any more.')
    expect(onRemove).not.toHaveBeenCalled()
  })

  it('a browser without the words shows the list, and offers neither to add nor to remove', () => {
    const list = (joined?: true) => expand(DevicesView({ read: { ...SAMPLE_DEVICES, joined } })) as Node
    expect(find(list(), testid('device-add-go')).map((n) => [n.props.href, text(n)])).toEqual([['#/security/devices/add', JOIN_TEXTS.add]])
    expect([find(list(true), testid('device-add-go')).length, text(list(true)).includes(NO_WORDS)]).toEqual([0, true])
    const read = { ...SAMPLE_DEVICES, joined: true as const }
    expect(find(expand(DevicesView({ read, block: '1' })), testid('device-remove'))).toHaveLength(0)
    expect(find(expand(RemoveView({ read, block: '1', onRemove: () => {} })), (n) => n.type === HoldButton)).toHaveLength(0)
  })

  const act = { step: null, started: undefined, busy: false, error: null }
  it('adding one: the code, the answer, then the words to compare over the hold', () => {
    const onAdd = vi.fn()
    const view = (p: Partial<Parameters<typeof AddDeviceView>[0]> = {}) => expand(AddDeviceView({
      chain: SAMPLE_JOIN.chain, code: SAMPLE_CODE, answer: '', onAnswer: () => {}, onNext: () => {}, onAdd, act, ...p })) as Node
    const next = (answer: string) => find(view({ answer }), testid('device-add-next'))[0].props.disabled
    expect(find(view(), testid('join-code'))[0].props.value).toBe(SAMPLE_CODE)
    expect([next(''), next('  '), next('winterlock-key-1.x')]).toEqual([true, true, false])
    // nothing to hold before the answer was read
    expect(find(view({ answer: 'x' }), (n) => n.type === HoldButton)).toHaveLength(0)

    const device = { ...SAMPLE_JOIN, type: 'leanSphincs160' as const, material: `0x${'11'.repeat(32)}` as const }
    expect(find(view({ device }), (n) => n.type === 'dd').map(text)).toEqual([
      SAMPLE_JOIN.code, JOIN_TEXTS.addsKey + JOIN_TEXTS.addsNote, 'Sepolia', 'Paid by the relayer: nothing leaves your wallet', `${DEVICE_TEXTS.manager}With a deadline, and sent at once`,
    ])
    // first of all whose device it is: matching words don't say that
    expect(find(view({ device }), (n) => n.type === 'p').slice(0, 2).map(text)).toEqual([JOIN_TEXTS.own, JOIN_TEXTS.compare])
    expect(text(find(view(), testid('code-own')))).toBe(JOIN_TEXTS.codeOwn)
    // while the answer is read, it can't be changed
    const reading = view({ answer: 'x', act: { ...act, busy: true, step: { label: JOIN_TEXTS.reading } } })
    expect([find(reading, testid('join-answer-entry'))[0].props.disabled, find(reading, testid('device-add-next')).length]).toEqual([true, 0])
    expect(find(view({ device }), (n) => n.type === HoldButton)).toHaveLength(1)
    const busy = view({ device, act: { ...act, busy: true, step: { label: 'Adding the device' } } })
    expect([find(busy, (n) => n.type === HoldButton).length, busy.props.back]).toEqual([0, undefined])
    expect(text(view({ device, done: true }))).toContain(JOIN_TEXTS.addedLead('Sepolia'))
    expect(onAdd).not.toHaveBeenCalled()
  })

  it('joining: the code, then the wallet’s address and this browser’s words beside its answer', () => {
    const view = (p: Partial<Parameters<typeof JoinView>[0]> = {}) => expand(JoinView({ code: '', onCode: () => {}, onNext: () => {}, onAnother: () => {}, act, ...p })) as Node
    expect(find(view(), testid('join-next'))[0].props.disabled).toBe(true)
    const answered = view({ joining: SAMPLE_JOIN })
    expect(find(answered, testid('join-answer-text'))[0].props.value).toBe(SAMPLE_JOIN.answer)
    expect(text(find(answered, testid('join-words')))).toContain(SAMPLE_JOIN.code)
    expect(text(answered)).toContain(JOIN_TEXTS.same)
    // out of date: the code again, and the old answer gone
    const stale = view({ joining: SAMPLE_JOIN, stale: true })
    expect([find(stale, testid('join-stale')).length, find(stale, testid('join-code-entry')).length, find(stale, testid('join-answer-text')).length]).toEqual([1, 1, 0])
  })
})

describe('the way from the own account on Security’s changes', () => {
  const act = { step: null, started: undefined, busy: false, error: null }
  const slot = h('p', { 'data-testid': 'own-slot' }, 'Send it yourself')
  const slots = (screen: unknown) => find(expand(screen), testid('own-slot')).length

  it('a removal: on its review, over the hold, where the screen is given one', () => {
    const view = (p: Partial<Parameters<typeof RemoveView>[0]> = {}) => RemoveView({ read: SAMPLE_DEVICES, block: '1', onRemove: () => {}, ...p })
    expect([slots(view()), slots(view({ own: slot }))]).toEqual([0, 1])
    // after the error that opened it, and before the hold
    const order = kids(expand(view({ own: slot, act: { ...act, error: 'Try again in a minute.' } }))).map((n) => (n as Node).props['data-testid'] ?? (n as Node).type)
    expect(order.slice(-3)).toEqual(['error', 'own-slot', ScreenFoot])
    // not once it is done, and not for this browser's own keys
    expect([slots(view({ own: slot, done: true })), slots(view({ own: slot, block: '0' }))]).toEqual([0, 0])
    // while the relayer's removal runs, the fold stays: it is the screen's to disable
    expect(slots(view({ own: slot, act: { ...act, busy: true, step: { label: 'Removing the device' } } }))).toBe(1)
  })

  it('a new device: on the review with the words to compare, not before the answer was read', () => {
    const device = { ...SAMPLE_JOIN, type: 'leanSphincs160' as const, material: `0x${'11'.repeat(32)}` as const }
    const view = (p: Partial<Parameters<typeof AddDeviceView>[0]> = {}) => AddDeviceView({
      chain: SAMPLE_JOIN.chain, code: SAMPLE_CODE, answer: '', onAnswer: () => {}, onNext: () => {}, onAdd: () => {}, act, ...p })
    expect([slots(view({ own: slot })), slots(view({ device })), slots(view({ device, own: slot })), slots(view({ device, own: slot, done: true }))]).toEqual([0, 0, 1, 0])
  })

  it('once a call is prepared for the own account, the review says who pays then and when it is sent', () => {
    const lines = (screen: unknown, ids: [string, string]) => ids.map((id) => text(find(expand(screen), testid(id))[0]))
    const removal = (ownCall?: boolean) => lines(RemoveView({ read: SAMPLE_DEVICES, block: '1', onRemove: () => {}, own: slot, ownCall }), ['removal-fee', 'removal-signed'])
    expect(removal()).toEqual(['Network feePaid by the relayer: nothing leaves your wallet', 'Signed withYour manager key, in this browserWith a deadline, and sent at once'])
    expect(removal(true)).toEqual(['Network feePaid by the account that sends it: nothing leaves your wallet', 'Signed withYour manager key, in this browserWith a deadline, and sent when your account sends it'])
    const device = { ...SAMPLE_JOIN, type: 'leanSphincs160' as const, material: `0x${'11'.repeat(32)}` as const }
    const added = (ownCall?: boolean) => lines(AddDeviceView({
      chain: SAMPLE_JOIN.chain, code: SAMPLE_CODE, answer: '', onAnswer: () => {}, onNext: () => {}, onAdd: () => {}, act, device, own: slot, ownCall }), ['device-add-fee', 'device-add-signed'])
    expect(added()).toEqual(removal())
    expect(added(true)).toEqual(removal(true))
    expect([SECURITY_TEXTS.feeOwn, SECURITY_TEXTS.signedNoteOwn]).toEqual(['Paid by the account that sends it: nothing leaves your wallet', 'With a deadline, and sent when your account sends it'])
  })

  const word = (n: number) => `0x${n.toString(16).padStart(64, '0')}` as const
  const read = (networks: WordsNetwork[]): WordsRead => ({ genesis: word(1), safe: SAMPLE_DEVICES.safe, networks, places: [], to: word(2), payment: word(3), newest: word(2) })
  const start = (networks: WordsNetwork[], own?: (n: WordsNetwork) => unknown) =>
    expand(ChangeStart({ read: read(networks), act, onGo: () => {}, onAnew: () => {}, own: own as never })) as Node

  it('a change of words: a fold for each network whose change is approved and whose wallet is there', () => {
    const networks: WordsNetwork[] = [
      { chain: 11155111, state: 'new' }, { chain: 421614, state: 'old', ready: true, first: true },
      { chain: 84532, state: 'half', ready: true }, { chain: 31337, state: 'old', first: true },
    ]
    expect(networks.map(ownSendable)).toEqual([false, true, true, false])
    const own = vi.fn((n: WordsNetwork) => h('p', { 'data-testid': 'own-slot', 'data-chain': n.chain }, 'Send it yourself'))
    const tree = start(networks, own)
    // done, or not approved yet: none
    expect(find(tree, testid('own-slot')).map((n) => n.props['data-chain'])).toEqual([421614, 84532])
    expect(find(tree, testid('words-own-absent'))).toEqual([])
    // the list says which networks have the new words and which are still open
    expect(find(tree, testid('words-network')).map((n) => [n.props['data-chain'], n.props['data-state']])).toEqual([[11155111, 'new'], [421614, 'old'], [84532, 'half'], [31337, 'old']])
    // a build without a relayer: the screen as it was
    expect(find(start(networks), testid('own-slot'))).toEqual([])
  })

  it('a change of words where the wallet isn’t set up: only the relayer can send it there, and the screen says so', () => {
    const networks: WordsNetwork[] = [{ chain: 421614, state: 'old', ready: true, first: true }, { chain: 84532, state: 'absent', ready: true, first: true }]
    const tree = start(networks, () => slot)
    expect(find(tree, testid('own-slot'))).toHaveLength(1)
    expect(find(tree, testid('words-own-absent')).map((n) => [n.props['data-chain'], text(n)])).toEqual([
      [84532, 'Your wallet isn’t set up on Base Sepolia yet. Only the relayer can send the change there.'],
    ])
    expect(WORDS_CHANGE_REFUSED.ownAbsent('Base Sepolia')).toBe(text(find(tree, testid('words-own-absent'))[0]))
    // nothing of it without the fold
    expect(find(start(networks), testid('words-own-absent'))).toEqual([])
  })

  it('a change handed out for the own account that can still be sent: no other new words before its time, with why', () => {
    const until = 1_800_003_600
    const at = clockTime(new Date(until * 1000))
    const open: WordsNetwork[] = [{ chain: 11155111, state: 'new' }, { chain: 84532, state: 'old', ready: true }, { chain: 421614, state: 'old', ready: true }]
    // nothing handed out: other new words can be made
    const before = start(open, () => slot)
    expect(text(find(before, testid('change-words-anew'))[0])).toBe('Make other new words instead')
    expect(find(before, testid('words-handed'))).toEqual([])
    expect(handedOn(open)).toBeUndefined()
    // handed out on one network, and on two: the latest of their times
    const one = open.map((n) => (n.chain === 84532 ? { ...n, handed: String(until) } : n))
    expect(handedOn(one)).toEqual({ chains: [84532], at })
    const tree = start(one, () => slot)
    expect(find(tree, testid('change-words-anew'))).toEqual([])
    expect(text(find(tree, testid('words-handed'))[0])).toBe(`You prepared this change on Base Sepolia for your own account to send. It can still be sent until ${at}, so other new words can’t be made before then.`)
    // the change itself goes on
    expect(find(tree, testid('change-words-go'))).toHaveLength(1)
    const two = one.map((n) => (n.chain === 421614 ? { ...n, handed: String(until - 600) } : n))
    expect(handedOn(two)).toEqual({ chains: [84532, 421614], at })
    expect(text(find(start(two, () => slot), testid('words-handed'))[0])).toContain('on Base Sepolia and Arbitrum Sepolia for your own account')
    // a network that can't be read keeps what was handed out for it
    expect(handedOn([{ chain: 84532, error: WORDS_UNREAD, handed: String(until) }])).toEqual({ chains: [84532], at })
    // the phone makes its new words itself: no such button there, and no sentence about it
    const phone = expand(ChangeStart({ read: { ...read(one), holder: 'phone' }, act, onGo: () => {}, onAnew: () => {}, own: (() => slot) as never })) as Node
    expect([find(phone, testid('change-words-anew')), find(phone, testid('words-handed'))]).toEqual([[], []])
  })

  it('a network whose endpoint gave no answer says so in plain words', () => {
    expect(WORDS_UNREAD).toBe('This network can’t be read right now.')
    const row = find(start([{ chain: 84532, error: WORDS_UNREAD }, { chain: 421614, state: 'old', first: true }]), testid('words-network'))[0]
    expect(text(row)).toContain('Base SepoliaThis network can’t be read right now.')
    expect(row.props['data-state']).toBe('unread')
  })

  it('after the own account’s call landed, the change shows as done only where the chain, as just read, shows its new words on every network', () => {
    const [to, payment] = [word(2), word(3)]
    const place = (chain: number, manager: string, pay: string) => ({ local: { chain }, there: true, root: { manager }, pays: true, payment: pay })
    const now = (places: ReturnType<typeof place>[], networks: WordsNetwork[]) => ({ ...read(networks), to: undefined, payment: undefined, places: places as never }) as WordsRead
    const both = now([place(84532, to, payment), place(421614, to, payment)], [{ chain: 84532, state: 'old', ready: true }, { chain: 421614, state: 'old' }])
    // the change is forgotten here, and both networks show its words
    expect(ownDone(both, to, payment, undefined)?.map((n) => [n.chain, n.state, n.ready])).toEqual([[84532, 'new', undefined], [421614, 'new', undefined]])
    // this browser still keeps it for a network: the change goes on
    expect(ownDone(both, to, payment, [421614])).toBeUndefined()
    // forgotten, but one network shows other words (another view of the wallet made other new
    // ones), or only their first half: nothing shows as done
    const other = now([place(84532, to, payment), place(421614, word(9), word(8))], both.networks)
    expect(ownDone(other, to, payment, undefined)).toBeUndefined()
    const half = now([place(84532, to, payment), place(421614, to, word(8))], both.networks)
    expect(ownDone(half, to, payment, undefined)).toBeUndefined()
    // a network that couldn't be read stays as it is in the list, and the screen never knew the change's words
    const unread = now([place(84532, to, payment)], [{ chain: 84532, state: 'old' }, { chain: 421614, error: WORDS_UNREAD }])
    expect(ownDone(unread, to, payment, undefined)?.map((n) => n.state ?? n.error)).toEqual(['new', WORDS_UNREAD])
    expect(ownDone(both, undefined, undefined, undefined)).toBeUndefined()
  })

  it('the relayer’s daily limit on changes of words names the own account only where the screen offers it', () => {
    const error = 'The relayer sends no more free changes of recovery words on Base Sepolia today. Try again after 01:00 your time.'
    const note = (n: WordsNetwork, own: boolean) => text(find(start([n], own ? () => slot : undefined), testid('words-network'))[0])
    const limited: WordsNetwork = { chain: 84532, state: 'old', ready: true, first: true, error, code: 'changes_daily_cap' }
    expect(note(limited, true)).toContain('Try again after 01:00 your time, or send it from your own account.')
    expect(note(limited, false)).toContain('Try again after 01:00 your time.')
    // where the wallet isn't there, and for another refusal: as the relayer's sentence stands
    expect(note({ ...limited, state: 'absent' }, true)).toContain('Try again after 01:00 your time.')
    expect(note({ ...limited, code: 'words_too_often' }, true)).not.toContain('own account')
  })
})

describe('the design copy', () => {
  const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  it('has the list’s groups and heading, and a row led by a network’s logo', () => {
    for (const s of ['.security', '.security__group', '.security__head', '.security__group > .list', '.list-row:has(> .net-logo)']) expect(CSS, s).toContain(`\n${s} {`)
  })
  it('has the code to compare: its box on its own surface, its label, the code in DM Mono in blocks', () => {
    const rule = (s: string) => CSS.slice(CSS.indexOf(`\n${s} {`), CSS.indexOf('}', CSS.indexOf(`\n${s} {`)))
    expect(rule('.pair-code')).toContain('background: var(--tint-surface)')
    expect(rule('.pair-code')).toContain('border: var(--rule-w) solid var(--field-edge)')
    expect(rule('.pair-code__label')).toContain('color: var(--text-muted)')
    expect(rule('.pair-code__value')).toContain('font-family: var(--font-mono)')
  })
})

describe('the play states', () => {
  it('are on the play page, each id once, each route a Security screen', () => {
    for (const s of SECURITY_STATES) expect(STATES).toContain(s)
    const ids = STATES.map((s) => s.id)
    expect(new Set(ids).size).toBe(ids.length)
    for (const s of SECURITY_STATES) {
      expect(/^\/(security|settings)\b/.test(s.route), s.id).toBe(true)
      const p = s.route.split('/').filter(Boolean)
      const r = flowRoute(p)
      if (r) expect(s.id).toBe(`security-${r.flow}-${r.step}`)
    }
    // every change's every step has a state
    for (const [id, f] of Object.entries(FLOWS)) for (const st of f.steps) expect(ids, `${id} ${st}`).toContain(`security-${id}-${st}`)
  })
})

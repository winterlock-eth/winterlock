// Adding a Safe (screens/join.tsx; design/components.css, 55): the switcher's "Add a Safe", the Safes
// you sign for and by address, the Safe and its step bar, this browser's key for it in plain words,
// the review, sending and end, the ask, the words, the design copy's rules and the play states.
// Nothing here renders preact: the hooks are a first render's, so the screens are called as
// functions and their trees walked, the components with effects kept as nodes.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { describe, expect, it, vi } from 'vitest'
import { openDb, putSetting } from '../src/lib/db'
import { TEXTS as MENU } from '../src/lib/account-menu'
import { page } from '../src/play/catalog'
import { JOIN_SAMPLE, JOIN_STATES } from '../src/play/states-join'
import { STATES } from '../src/play/states'
import { CHAIN, NOT_LISTED, OWNER, SAFE } from '../src/play/world'
import { KEY_TIPS } from '../src/screens/key-terms'
import { JOIN_TEXTS, JoinPage, KEY_ART, KEY_LOOKS, KEY_LOOK_KEY, KeyScreen, joinRoute, keyLook } from '../src/screens/join'
import { SafeCheck } from '../src/screens/safe-check'
import { Who } from '../src/screens/switcher'
import { AddrBlocks, AddrPic, Chevron, Glyph, HoldButton, NetworkMark, NetworkMarks, Progress, Screen, ScreenFoot, ShortAddr, Term } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
}))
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
const screenOf = (route: string) => expand(JoinPage({ p: route.split('/').filter(Boolean), owner: OWNER, sample: JOIN_SAMPLE })) as Node
const T = JOIN_TEXTS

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

  it('shows the Safe’s address, networks, a name for you and its check; Use this Safe here waits for the check', () => {
    const s = screenOf(joinRoute(CHAIN, SAFE))
    expect(s.props.title).toBe('Safe')
    expect(find(s, (n) => n.type === AddrBlocks)[0].props.value).toBe(SAFE)
    expect(text(find(s, testid('join-on'))[0])).toBe('On Sepolia and Base Sepolia')
    expect(find(s, testid('join-name'))[0].props.placeholder).toBe('Safe')
    const check = find(s, (n) => n.type === SafeCheck)[0]
    expect(check.props).toMatchObject({ chain: CHAIN, safe: SAFE, you: OWNER })
    const use = find(s, testid('join-use'))[0]
    expect(text(use)).toBe('Use this Safe here')
    expect(use.props.disabled).toBe(true)
  })

  describe('“A key for this Safe”, in three looks (Q218)', () => {
    const keyOf = (look?: 'a' | 'b' | 'c') => expand(KeyScreen({ chain: CHAIN, safe: SAFE, sample: JOIN_SAMPLE, look })) as Node
    const LEAD = 'This browser makes a new payment key that signs for this Safe alone.'

    it('A, where nothing is set: one sentence, the facts behind “What can this key do?”, Next', () => {
      const s = screenOf(joinRoute(CHAIN, SAFE, 'key'))
      expect(s.props.data).toEqual({ step: 'key', look: 'a' })
      expect(text(find(s, testid('join-key-lead'))[0])).toBe(LEAD)
      const more = find(s, testid('join-key-more'))[0]
      expect([more.type, more.props.class, more.props.open]).toEqual(['details', 'disclosure', undefined])
      expect(text(find(more, (n) => n.type === 'summary')[0])).toBe('What can this key do?')
      const facts = find(more, testid('join-key-facts'))[0]
      expect(find(facts, (n) => n.type === 'dt').map(text)).toEqual(['Can', 'Can’t', 'Kept', 'Added by'])
      expect(text(facts)).toContain('Your manager keyOn Sepolia and Base Sepolia, one transaction each')
      // the payment key in the sentence, the manager key in the fold, each with the glossary's tip
      expect(find(s, (n) => n.type === Term).map((n) => [text(n), n.props.tip])).toEqual([
        ['payment key', KEY_TIPS.payment],
        ['manager key', KEY_TIPS.manager],
      ])
      expect(find(s, testid('join-next'))[0].props.href).toBe(`#${joinRoute(CHAIN, SAFE, 'review')}`)
    })

    it('B: the picture of the key on a ring under the Safe, then the one sentence', () => {
      const s = keyOf('b')
      const pic = find(s, testid('join-key-pic'))[0]
      expect(pic.props['aria-hidden']).toBe('true')
      expect(find(pic, (n) => n.props.class === 'key-pic__row')).toHaveLength(KEY_ART.length)
      expect(find(pic, (n) => n.props.class === 'g-a').map(text)).toEqual(['#'])
      for (const [row, cls] of KEY_ART) expect(cls.length, row).toBeLessThanOrEqual(row.length)
      expect(Math.max(...KEY_ART.map(([row]) => row.length))).toBeLessThanOrEqual(30)
      expect(text(find(s, testid('join-key-lead'))[0])).toBe(LEAD)
      expect(find(s, testid('join-key-more'))).toHaveLength(0)
    })

    it('C: the one sentence, then what it can and can’t do, a line each with its mark', () => {
      const s = keyOf('c')
      const can = find(s, testid('join-key-can'))[0]
      expect(find(can, (n) => n.type === 'li').map((n) => [n.props.class, text(n)])).toEqual([
        ['state-mark state-mark--protected', 'Signs this Safe’s transactions'],
        ['state-mark state-mark--unknown', 'Never your wallet or another Safe'],
      ])
      expect(find(s, (n) => n.type === Term).map(text)).toEqual(['payment key'])
    })

    it('reads the look from this browser’s setting, A where none or another is set', async () => {
      expect(KEY_LOOKS).toEqual(['a', 'b', 'c'])
      expect(KEY_LOOK_KEY).toBe('join:keyLook')
      const db = await openDb(new IDBFactory())
      expect(await keyLook(db)).toBe('a')
      await putSetting(db, KEY_LOOK_KEY, 'c')
      expect(await keyLook(db)).toBe('c')
      await putSetting(db, KEY_LOOK_KEY, 'z')
      expect(await keyLook(db)).toBe('a')
    })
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
  })

  it('sends one transaction a network, then ends with what waits for your signature and the Safe to open', () => {
    const sending = screenOf(joinRoute(CHAIN, SAFE, 'sending'))
    expect(find(sending, testid('join-net')).map((n) => n.props['data-state'])).toEqual(['sent', 'done'])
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
  it('asks to be added with your signer address, what to ask once its check is read', () => {
    const s = screenOf(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask'))
    expect(s.props.title).toBe('Ask to be added')
    expect(find(s, (n) => n.type === AddrBlocks)[0].props.value).toBe(OWNER)
    expect(find(s, testid('join-ask-signers'))[0].props['data-ask']).toBe('reading')
    expect(find(s, testid('join-copy'))).toHaveLength(1)
    expect(find(s, testid('join-watch'))).toHaveLength(1)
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
    for (const rule of ['.join {', '.join__group {', '.join__head {', '.join__group > .list {', '.list-row:has(> .net-mark) {', '.key-pic {', '.key-pic__row {', '.key-can {']) expect(css, rule).toContain(rule)
  })
})

describe('the play states', () => {
  it('go in the order a member meets them, each in the catalog', () => {
    expect(JOIN_STATES.map((s) => s.id)).toEqual(['join-menu', 'join-find', 'join-scan', 'join-safe', 'join-key', 'join-key-b', 'join-key-c', 'join-review', 'join-sending', 'join-done', 'join-home', 'join-switched', 'join-not-signer', 'join-ask'])
    for (const s of JOIN_STATES) expect(STATES.filter((t) => t.id === s.id), s.id).toHaveLength(1)
    expect(JOIN_STATES.find((s) => s.id === 'join-key')!.route).toBe(joinRoute(CHAIN, SAFE, 'key'))
    expect(JOIN_STATES.find((s) => s.id === 'join-ask')!.route).toBe(joinRoute(CHAIN, NOT_LISTED.threeKeys, 'ask'))
  })
})

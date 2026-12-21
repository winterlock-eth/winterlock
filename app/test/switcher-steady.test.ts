// The account bar from one screen to the next (Q208, #295): each screen has a switcher
// of its own (ui.tsx, Screen), made anew on each move. Its first frame names the account the last
// one named, its picture and its name, and no later frame changes them while the account stays;
// before, it showed the # mark alone, then "No wallet or Safe yet", for a frame each. A small
// stand-in for preact's hooks runs the switcher as preact does: state kept between renders, one
// render a microtask after a change, effects after a render where their inputs changed, each
// frame kept.

import { IDBFactory } from 'fake-indexeddb'
import { getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'

type Effect = { deps?: unknown[]; run?: () => unknown; cleanup?: () => void }
type Instance = { slots: unknown[]; effects: Effect[]; i: number; e: number; queued: boolean; render: () => void }

const H = vi.hoisted(() => ({ at: null as Instance | null, contexts: new Map<unknown, unknown>() }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (init: unknown) => {
    const c = H.at!
    const i = c.i++
    if (!(i in c.slots)) c.slots[i] = typeof init === 'function' ? (init as () => unknown)() : init
    const set = (v: unknown) => {
      const next = typeof v === 'function' ? (v as (was: unknown) => unknown)(c.slots[i]) : v
      if (Object.is(next, c.slots[i])) return
      c.slots[i] = next
      if (!c.queued) {
        c.queued = true
        queueMicrotask(c.render)
      }
    }
    return [c.slots[i], set]
  },
  useEffect: (run: () => unknown, deps?: unknown[]) => {
    const c = H.at!
    const i = c.e++
    const was = c.effects[i]
    const changed = !was || !deps || !was.deps || deps.some((d, k) => !Object.is(d, was.deps![k]))
    c.effects[i] = changed ? { deps, run, cleanup: was?.cleanup } : { ...was, run: undefined }
  },
  useRef: (current: unknown) => {
    const c = H.at!
    const i = c.i++
    if (!(i in c.slots)) c.slots[i] = { current }
    return c.slots[i]
  },
  useId: () => 'id',
  useContext: (ctx: unknown) => H.contexts.get(ctx) ?? null,
}))

// no network: whether the member's own wallet is created stays unread
vi.mock('../src/lib/chain', async (orig) => ({
  ...(await orig<typeof import('../src/lib/chain')>()),
  ctxFor: () => Promise.reject(new Error('offline')),
}))

import { AppContext } from '../src/app'
import { chooseSafe } from '../src/lib/current'
import { enabledChains } from '../src/lib/chains'
import { openDb } from '../src/lib/db'
import { addSafe } from '../src/lib/safe-list'
import { waitingForYou } from '../src/lib/waiting-badge'
import { SafeSwitch, SwitcherReading, WaitsForYouContext, Who } from '../src/screens/switcher'
import { AddrPic, InBar, Mark } from '../src/ui'

const OWNER = getAddress('0x00000000000000000000000000000000000000a1')
const OTHER = getAddress('0x00000000000000000000000000000000000000b2')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')

type Node = { type: unknown; props: Record<string, unknown> & { children?: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const all = (n: unknown, ok: (n: Node) => boolean): Node[] => [...(isNode(n) && ok(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => all(x, ok))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

/** What a frame of the switcher shows in the bar: "#" (the mark alone), "…" (the account's place
 * held while the list is read, design/components.css, 59), the account's name and its picture's
 * address, or the toggle's words where it names no account. */
function bar(frame: unknown): string {
  if (isNode(frame) && frame.type === Mark) return '#'
  if (isNode(frame) && frame.type === SwitcherReading) return '…'
  const [toggle] = all(frame, (n) => n.props['data-testid'] === 'safe-switch')
  const [pic] = all(toggle, (n) => n.type === AddrPic)
  const [who] = all(toggle, (n) => n.type === Who)
  if (!pic || !who) return text(toggle)
  return `${(who.props.lines as { name: string }).name} ${pic.props.address}`
}

/** A switcher made, as a screen makes it: each of its frames, the way to wait until it has read,
 * and the way to take it away, as the screen's next move does. */
function mount() {
  const frames: unknown[] = []
  const c: Instance = {
    slots: [],
    effects: [],
    i: 0,
    e: 0,
    queued: false,
    render: () => {
      c.queued = false
      c.i = 0
      c.e = 0
      H.at = c
      frames.push(SafeSwitch())
      H.at = null
      for (const f of c.effects) {
        if (!f.run) continue
        f.cleanup?.()
        const r = f.run()
        f.run = undefined
        f.cleanup = typeof r === 'function' ? (r as () => void) : undefined
      }
    },
  }
  c.render()
  return {
    frames,
    /** until no frame came for a while: the reads done */
    async settled() {
      for (let quiet = 0; quiet < 5; ) {
        const n = frames.length
        await new Promise((r) => setTimeout(r, 10))
        quiet = frames.length === n ? quiet + 1 : 0
      }
    },
    unmount: () => c.effects.forEach((f) => f.cleanup?.()),
  }
}

async function member(owner = OWNER) {
  const db = await openDb(new IDBFactory())
  const chain = enabledChains()[0].id
  await addSafe(db, chain, SAFE)
  await chooseSafe(db, chain, SAFE)
  H.contexts = new Map<unknown, unknown>([
    [AppContext, { env: { db }, safeAccount: { owner }, reload: async () => {} }],
    [InBar, true],
    // the count badge's source with no provider, its default: the background's count
    [WaitsForYouContext, waitingForYou],
  ])
  return db
}

beforeEach(() => {
  vi.stubGlobal('location', { hash: '#/security' })
  vi.stubGlobal('addEventListener', () => {})
  vi.stubGlobal('removeEventListener', () => {})
})
afterEach(() => vi.unstubAllGlobals())

describe('the account bar from one screen to the next (Q208, #295)', () => {
  it('the first read names the account in one go: its place held, then the Safe, never another account or “No wallet or Safe yet” between', async () => {
    await member()
    const first = mount()
    await first.settled()
    first.unmount()
    expect([...new Set(first.frames.map(bar))]).toEqual(['…', `Safe ${SAFE}`])
  })

  it('the next screen’s switcher names the Safe from its first frame, its name and picture, and no frame changes them', async () => {
    await member()
    const security = mount()
    await security.settled()
    security.unmount()
    for (const hash of ['#/security/lock', `#/safe/${enabledChains()[0].id}/${SAFE}/send`]) {
      vi.stubGlobal('location', { hash })
      const next = mount()
      await next.settled()
      next.unmount()
      expect(next.frames.map(bar), hash).toEqual(next.frames.map(() => `Safe ${SAFE}`))
    }
  })

  it('a renamed Safe keeps its new name on the next screen', async () => {
    const db = await member()
    const first = mount()
    await first.settled()
    first.unmount()
    const { renameSafe } = await import('../src/lib/account-menu')
    await renameSafe(db, enabledChains()[0].id, SAFE, 'Treasury')
    const next = mount()
    await next.settled()
    next.unmount()
    expect(next.frames.map(bar).at(-1)).toBe(`Safe: Treasury ${SAFE}`)
  })

  it('another signer in the same browser never sees the last one’s accounts: the account’s place held until its own are read', async () => {
    await member()
    const first = mount()
    await first.settled()
    first.unmount()
    const app = H.contexts.get(AppContext) as { safeAccount: { owner: string } }
    app.safeAccount = { owner: OTHER }
    const next = mount()
    expect(bar(next.frames[0])).toBe('…')
    await next.settled()
    next.unmount()
  })
})

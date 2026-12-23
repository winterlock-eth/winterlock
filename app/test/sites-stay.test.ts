// A site connected to the wallet stays connected on every screen (Max, Q324): the wallet keeps one
// screen across its routes, Security's too (wallet.tsx), so preact keeps its state from one route to
// the next; a route change reads the wallet again under the screen shown, and the site listener
// (screens/flat-sites.tsx, useFlatSites) runs on. Only a Disconnect, a lock or a forget ends the
// connection. A site's request that arrives on another screen opens over it from its bar. A small
// stand-in for preact's hooks runs the screen as preact does (switcher-steady.test.ts): state kept
// between renders, one render a microtask after a change, effects after a render where their inputs
// changed, each frame kept.

import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'

type Effect = { deps?: unknown[]; run?: () => unknown; cleanup?: () => void }
type Instance = { slots: unknown[]; effects: Effect[]; i: number; e: number; queued: boolean; render: () => void }

const H = vi.hoisted(() => ({
  at: null as Instance | null,
  contexts: new Map<unknown, unknown>(),
  /** the site listener: how often it started and closed, and its way to show a site's request */
  opened: 0,
  closed: 0,
  display: undefined as ((ask?: unknown) => void) | undefined,
  /** the pages it disconnected: tab and origin */
  disconnected: [] as [number, string][],
}))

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
  useMemo: (make: () => unknown) => {
    const c = H.at!
    const i = c.i++
    if (!(i in c.slots)) c.slots[i] = make()
    return c.slots[i]
  },
  useContext: (ctx: unknown) => H.contexts.get(ctx) ?? null,
}))

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OWNER = getAddress('0x00000000000000000000000000000000000000a1')
const ORIGIN = 'http://127.0.0.1:5300'
const HOME = `/safe/31337/${SAFE}`

// the local Anvil wallet, read: a Safe with nothing waiting, each read a new object
vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  stored: async () => ({ chain: 31337 }),
  walletKeys: async () => null,
  connectFlat: async () => ({ chain: 31337 }),
  readFlat: async () => ({ owner: OWNER, safe: SAFE, nonce: 0n, balance: 0n, registration: '0x01' }),
  readPendingFlat: async () => undefined,
  lastFlatOutcome: async () => undefined,
  flatNotices: async () => [],
}))
vi.mock('../src/screens/intro', async (orig) => ({ ...(await orig<typeof import('../src/screens/intro')>()), hasLocalWallet: async () => true }))
vi.mock('../src/lib/browser-profile', async (orig) => ({ ...(await orig<typeof import('../src/lib/browser-profile')>()), assertWalletProfile: async () => {} }))
vi.mock('../src/lib/platform', async (orig) => ({ ...(await orig<typeof import('../src/lib/platform')>()), mayHoldKeys: () => false }))
// the side panel, its window's active tab at the site, connected
vi.mock('../src/lib/extension', async (orig) => ({ ...(await orig<typeof import('../src/lib/extension')>()), inPanel: async () => true }))
vi.mock('../src/lib/site-here', async (orig) => ({
  ...(await orig<typeof import('../src/lib/site-here')>()),
  startSiteHere: async () => () => {},
  watchActiveSite: () => () => {},
  activeTabId: () => 7,
  activeSite: () => ORIGIN,
}))
vi.mock('../src/lib/flat-dapps', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-dapps')>()),
  flatDapps: (_env: unknown, _local: unknown, _wallet: unknown, display: (ask?: unknown) => void) => {
    H.display = display
    return { connected: () => true, connections: () => [{ tab: 7, origin: ORIGIN }], disconnect: (tab: number, origin: string) => void H.disconnected.push([tab, origin]) }
  },
}))
vi.mock('../src/lib/dapp-port', async (orig) => ({
  ...(await orig<typeof import('../src/lib/dapp-port')>()),
  listenDapps: async () => {
    H.opened++
    return () => {
      H.closed++
    }
  },
}))

import type { VNode } from 'preact'
import BrowserWallet from '../src/screens/browser-wallet'
import { FlatConnectedSites, FlatSiteAsk, FlatSiteBar } from '../src/screens/flat-sites'
import { HeaderAlerts, HeaderSheet, HeaderStrip } from '../src/ui'
import { WalletContext } from '../src/wallet-context'

type Node = { type: unknown; key?: unknown; props: Record<string, unknown> & { children?: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat(Infinity).filter((c) => c !== undefined && c !== null && c !== false) : [])
const all = (n: unknown, ok: (n: Node) => boolean): Node[] => [...(isNode(n) && ok(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => all(x, ok))]
/** the screen a frame shows: its test id, or its component's name */
const screenOf = (frame: unknown): string => {
  const [main] = all(frame, (n) => typeof n.props.testid === 'string')
  if (main) return String(main.props.testid)
  const [screen] = all(frame, (n) => typeof n.type === 'function' && n.type !== HeaderAlerts.Provider && n.type !== HeaderSheet.Provider && n.type !== HeaderStrip.Provider)
  return screen ? (screen.type as { name: string }).name : ''
}

/** The wallet's one screen, as wallet.tsx shows it: its frames, the way to move to another route
 * (the same screen, new props, as preact keeps it), to wait until it has read, and to take it away,
 * as a lock does. */
function mount(path: string) {
  const frames: { path: string; frame: VNode }[] = []
  const c: Instance & { path: string } = {
    path,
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
      frames.push({ path: c.path, frame: BrowserWallet({ path: c.path }) })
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
    last: () => frames.at(-1)!.frame,
    async settled() {
      for (let quiet = 0; quiet < 5; ) {
        const n = frames.length
        await new Promise((r) => setTimeout(r, 10))
        quiet = frames.length === n ? quiet + 1 : 0
      }
    },
    go(next: string) {
      c.path = next
      c.render()
    },
    unmount: () => c.effects.forEach((f) => f.cleanup?.()),
  }
}

describe('a connected site on every screen of the wallet', () => {
  it('wallet.tsx shows one wallet screen on each route, Security’s too: no key per route, so preact keeps it', () => {
    const wallet = readFileSync(new URL('../src/wallet.tsx', import.meta.url), 'utf8')
    expect(wallet).toContain("if (mode === 'ordinary') return <BrowserWallet path={path} />")
    expect(wallet).not.toMatch(/<BrowserWallet key=/)
    expect(wallet).not.toMatch(/<Security /)
  })

  it('a route change never disconnects the site: the listener starts once and runs on Receive, Send, Activity, a token’s page and Settings; a request that arrives on Settings opens over it from its bar', async () => {
    H.contexts = new Map<unknown, unknown>([[WalletContext, { env: { db: {}, core: {} } }]])
    H.opened = 0
    H.closed = 0
    const w = mount('/')
    await w.settled()
    expect(screenOf(w.last())).toBe('safe')
    expect(H.opened).toBe(1)
    const bar = () => all(w.last(), (n) => n.type === FlatSiteBar)[0]?.props.connection as { origin: string } | undefined
    expect(bar()?.origin).toBe(ORIGIN)
    const read = w.frames.length
    const screens: Record<string, string> = {
      [`${HOME}/receive`]: 'receive',
      [`${HOME}/send`]: 'WalletSend',
      [`${HOME}/activity`]: 'FlatActivity',
      [`${HOME}/token/native`]: 'FlatToken',
      '/settings': 'settings',
      '/': 'safe',
    }
    for (const [path, screen] of Object.entries(screens)) {
      w.go(path)
      await w.settled()
      expect(screenOf(w.last()), path).toBe(screen)
      expect([H.opened, H.closed], path).toEqual([1, 0])
    }
    // each move kept the screen it showed until the wallet was read again: never "Opening wallet"
    expect(w.frames.slice(read).map((f) => screenOf(f.frame))).not.toContain('wallet-setup')
    // the site bar on Home alone (Max, Q226)
    expect(bar()?.origin).toBe(ORIGIN)
    for (const path of [`${HOME}/receive`, '/settings']) {
      w.go(path)
      await w.settled()
      expect(bar(), path).toBeUndefined()
    }

    // a site's request while Settings shows: over it from its bar, the same review as Home's
    // (flat-sites.tsx, useFlatSiteAsk)
    const ask = { id: 1, origin: ORIGIN, chain: 31337 }
    const sheetOf = (frame: unknown) => all(frame, (n) => n.type === HeaderSheet.Provider)[0]?.props.value
    H.display!(ask)
    await w.settled()
    const frame = w.last()
    expect(screenOf(frame)).toBe('settings')
    expect((frame as unknown as Node).type).toBe(HeaderAlerts.Provider)
    const [review] = all(sheetOf(frame), (n) => n.type === FlatSiteAsk)
    expect(review.props.ask).toBe(ask)
    // and on Home, the pending screen's route, Receive, Activity and a token's page too
    for (const path of ['/', `${HOME}/send`, `${HOME}/receive`, `${HOME}/activity`, `${HOME}/token/native`]) {
      w.go(path)
      await w.settled()
      const shown = w.last() as unknown as Node
      expect(shown.type, path).toBe(HeaderAlerts.Provider)
      expect(all(sheetOf(shown), (n) => n.type === FlatSiteAsk)[0]?.props.ask, path).toBe(ask)
      // never in the screen's own body as well
      expect(all(shown.props.children, (n) => n.type === FlatSiteAsk), path).toHaveLength(0)
    }
    expect([H.opened, H.closed]).toEqual([1, 0])

    // a lock takes the screen away (screens/lock.tsx, VaultGate), and the connection with it
    w.unmount()
    expect(H.closed).toBe(1)
  })

  it('the local build: Connected sites from Home’s menu, the site connected and its Disconnect, which ends the connection in its tab; the listener runs on', async () => {
    H.contexts = new Map<unknown, unknown>([[WalletContext, { env: { db: {}, core: {} } }]])
    H.opened = 0
    H.closed = 0
    H.disconnected = []
    const w = mount('/')
    await w.settled()
    // Home's menu: "This wallet", Connected sites
    const [home] = all(w.last(), (n) => n.props.testid === 'safe')
    expect(home.props.menu).toEqual({ label: 'This wallet', actions: [{ label: 'Connected sites', href: `#${HOME}/sites`, testid: 'menu-sites' }] })
    w.go(`${HOME}/sites`)
    await w.settled()
    const [screen] = all(w.last(), (n) => n.props.testid === 'home-sites')
    expect([screen.props.title, screen.props.back]).toEqual(['Connected sites', '/'])
    const [list] = all(screen, (n) => n.type === FlatConnectedSites)
    const connected = list.props.connected as { origin: string; disconnect: () => void }[]
    expect([connected.map((c) => c.origin), list.props.here]).toEqual([[ORIGIN], { chain: 31337, safe: SAFE }])
    connected[0].disconnect()
    expect(H.disconnected).toEqual([[7, ORIGIN]])
    expect([H.opened, H.closed]).toEqual([1, 0])
    w.unmount()
  })
})

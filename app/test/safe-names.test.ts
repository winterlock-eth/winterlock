// A Safe renamed in the switcher, by its name on every screen that names it (#145): Home's title and
// the address label under Details, a site's prompts ("Sign as …", "From
// …", the Safes it may connect to), the batch's screen, Connected sites, and
// a rename reaching a screen already open. Nothing here renders preact: the hooks below keep each component's state between its calls, and run only the
// effects of the Safes' names (screens/switcher.tsx, useSafeNames), or every effect where a test
// says so, with no network; the components are called as functions and their trees walked, the
// components in them left uncalled.

import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { renameSafe } from '../src/lib/account-menu'
import { addSafe } from '../src/lib/safe-list'
import { type Ask, type Site, asks, enqueue } from '../src/lib/dapp-ext'
import { type SafeAccount, type Hex, putSetting } from '../src/lib/db'
import { soloSafe } from '../src/lib/solo'
import { BatchScreen, CallsAsk } from '../src/screens/batch'
import { ConnectedSiteRow, ConnectedSites, DappAskScreen } from '../src/screens/dapp-ask'
import { SafeScreen } from '../src/screens/safe-home'
import { Addr } from '../src/ui'
import { freshDb, randAddress } from './helpers'

/** One component's hooks: its state's slots, in the order it calls them; the effects that ran, and
 * their stops; whether every effect runs, or only the names' (inside useSafeNames). A state set
 * late, after its test, sets the slot of its own run. */
interface Run {
  slots: unknown[]
  at: number
  ran: Set<number>
  stops: (() => void)[]
  every: boolean
}
const fresh = (every = false): Run => ({ slots: [], at: 0, ran: new Set(), stops: [], every })
const hooks = { run: fresh(), names: 0, app: null as unknown }
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => {
    const r = hooks.run
    const at = r.at++
    if (!(at in r.slots)) r.slots[at] = typeof v === 'function' ? (v as () => unknown)() : v
    return [r.slots[at], (x: unknown) => (r.slots[at] = typeof x === 'function' ? (x as (o: unknown) => unknown)(r.slots[at]) : x)]
  },
  useEffect: (f: () => unknown) => {
    const r = hooks.run
    const at = r.at++
    if (r.ran.has(at) || !(r.every || hooks.names > 0)) return
    r.ran.add(at)
    const stop = f()
    if (typeof stop === 'function') r.stops.push(stop as () => void)
  },
  useLayoutEffect: () => {},
  useRef: (current: unknown) => {
    const r = hooks.run
    const at = r.at++
    if (!(at in r.slots)) r.slots[at] = { current }
    return r.slots[at]
  },
  useContext: () => hooks.app,
  useId: () => 'id',
  useMemo: (f: () => unknown) => f(),
  useCallback: (f: unknown) => f,
}))
// the Safes' names' effects run: they read the list and watch it
vi.mock('../src/screens/switcher', async (orig) => {
  const m = await orig<typeof import('../src/screens/switcher')>()
  const running =
    <T>(hook: () => T) =>
    () => {
      hooks.names++
      try {
        return hook()
      } finally {
        hooks.names--
      }
    }
  return { ...m, useSafeNames: running(m.useSafeNames), useJoinedSafes: running(m.useJoinedSafes) }
})

/** A new component's hooks, which stop the last one's watching. */
function anew(every = false) {
  for (const stop of hooks.run.stops) stop()
  hooks.run = fresh(every)
}

afterEach(() => {
  anew()
  for (const a of asks()) a.fail(new Error('test over') as never)
  vi.unstubAllGlobals()
})

const SEPOLIA = 11155111
const owner = randAddress()
const dev: SafeAccount = { owner }

/** A browser whose list holds a team Safe named `name` (none: not named). */
async function browser(name?: string) {
  const { db } = await freshDb()
  const safe = randAddress()
  await addSafe(db, SEPOLIA, safe)
  if (name) await renameSafe(db, SEPOLIA, safe, name)
  hooks.app = { env: { db }, safeAccount: dev }
  return { db, safe }
}

/** The component called, then again, its state kept, once what its effects read is in. */
async function draw<P>(c: (p: P) => unknown, props: P): Promise<Node> {
  hooks.run.at = 0
  c(props)
  for (let i = 0; i < 20; i++) await new Promise((r) => setTimeout(r, 5))
  hooks.run.at = 0
  return c(props) as Node
}

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n.flat() : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const short = (a: string) => `${a.slice(0, 8)}…${a.slice(-6)}`

describe('Home and Details', () => {
  /** Home, under its dialog (screens/ask-team.tsx) */
  const drawHome = async (safe: Address) => (await draw(SafeScreen, { chain: SEPOLIA, safe })).props.under as Awaited<ReturnType<typeof draw>>

  it('Home’s title, which a screen reader hears beside the bar: “Safe: ” and the name, its short address after it', async () => {
    const { safe } = await browser('Treasury')
    const home = await drawHome(safe)
    expect(home.props.title).toBe(`Safe: Treasury, ${short(safe)}`)
    expect(home.props.testid).toBe('safe')
  })

  it('the address label under Details: the same name, on its network', async () => {
    const { safe } = await browser('Treasury')
    const details = await draw(SafeScreen, { chain: SEPOLIA, safe, view: 'details' as const })
    const [label] = find(details, (n) => n.type === Addr).map((n) => n.props.label)
    expect(label).toBe(`Safe: Treasury, ${short(safe)} on Sepolia`)
  })

  it('the wallet’s Details: its address, then the Winterlock signer’s; a Safe’s have its own alone', async () => {
    const { db, safe } = await browser('Treasury')
    const at = async (s: Address) => find(await draw(SafeScreen, { chain: SEPOLIA, safe: s, view: 'details' as const }), (n) => n.type === Addr).map((n) => [n.props.label, n.props.value])
    expect((await at(safe)).map(([, value]) => value)).toEqual([safe])
    anew()
    await addSafe(db, SEPOLIA, soloSafe(owner), true)
    expect(await at(soloSafe(owner))).toEqual([
      ['Your Winterlock Wallet on Sepolia', soloSafe(owner)],
      ['Your Winterlock signer', getAddress(owner)],
    ])
  })

  it('a Safe not named keeps “Safe” and its short address; the wallet, “Winterlock Wallet”', async () => {
    const { db, safe } = await browser()
    expect((await drawHome(safe)).props.title).toBe(`Safe ${short(safe)}`)
    anew()
    await addSafe(db, SEPOLIA, soloSafe(owner), true)
    expect((await drawHome(soloSafe(owner))).props.title).toBe('Winterlock Wallet')
  })

  it('a rename reaches Home while it is open, behind the menu: its title follows without a reload', async () => {
    const { db, safe } = await browser('Treasury')
    expect((await drawHome(safe)).props.title).toBe(`Safe: Treasury, ${short(safe)}`)
    await renameSafe(db, SEPOLIA, safe, 'Ops fund')
    expect((await drawHome(safe)).props.title).toBe(`Safe: Ops fund, ${short(safe)}`)
    // its name taken away: its own back
    await renameSafe(db, SEPOLIA, safe, '')
    expect((await drawHome(safe)).props.title).toBe(`Safe ${short(safe)}`)
  })
})

describe('a site’s prompts', () => {
  const site = (safe: Address): Site => ({ origin: 'https://app.example', chain: SEPOLIA, safe, at: 1 })
  /** The request's own panel, in the request screen (DappAskScreen), called as it is drawn there. */
  async function prompt(): Promise<Node> {
    const screen = await draw(DappAskScreen, {})
    const [ask] = find(screen, (n) => typeof n.type === 'function' && /Ask$/.test((n.type as { name: string }).name) && 'a' in n.props)
    anew()
    return draw(ask.type as (p: unknown) => unknown, ask.props)
  }
  const message = (): Ask['want'] => ({ kind: 'message', method: 'personal_sign', hash: `0x${'11'.repeat(32)}` as Hex, view: { text: 'Hello' } as never })

  it('a message: “Sign as ” the name; a refused one: “Asked of ” the name, the short address after it', async () => {
    const { safe } = await browser('Treasury')
    void enqueue({ origin: 'https://app.example', tabId: null }, site(safe), message()).catch(() => {})
    expect((await prompt()).props.title).toBe('Sign as Treasury')
    asks()[0].fail(new Error('next') as never)
    void enqueue({ origin: 'https://app.example', tabId: null }, site(safe), { ...message(), check: { refused: { why: 'a test' } } as never } as Ask['want']).catch(() => {})
    const refused = await prompt()
    expect(text(find(refused.props.account, (n) => n.props['data-testid'] === 'dapp-account')[0])).toContain('Asked of Treasury')
  })

  it('a transaction: “From ” the name; a Safe not named: “From the Safe”, the wallet “From your wallet”', async () => {
    const { db, safe } = await browser('Treasury')
    const tx = (to: Address): Ask['want'] => ({ kind: 'tx', call: { to, value: 0n, data: '0x', operation: 0 } as never })
    void enqueue({ origin: 'https://app.example', tabId: null }, site(safe), tx(randAddress())).catch(() => {})
    expect((await prompt()).props.title).toBe('From Treasury')
    asks()[0].fail(new Error('next') as never)
    const other = randAddress()
    await addSafe(db, SEPOLIA, other)
    void enqueue({ origin: 'https://app.example', tabId: null }, site(other), tx(randAddress())).catch(() => {})
    expect((await prompt()).props.title).toBe('From the Safe')
    asks()[0].fail(new Error('next') as never)
    void enqueue({ origin: 'https://app.example', tabId: null }, site(soloSafe(owner)), tx(randAddress())).catch(() => {})
    expect((await prompt()).props.title).toBe('From your wallet')
  })

  it('calls asked together: “From ” the name', async () => {
    const { safe } = await browser('Treasury')
    const a = { origin: 'https://app.example', tabId: null, id: 1, site: site(safe), want: { kind: 'calls', calls: [{ to: randAddress(), value: 0n, data: '0x' }] }, started: false } as unknown as Ask
    expect((await draw(CallsAsk, { a, dev })).props.title).toBe('From Treasury')
  })

  it('connecting: the Safes it may connect to, each by its name, “Safe” where it has none, the wallet first', async () => {
    vi.stubGlobal('fetch', () => Promise.reject(new TypeError('offline')))
    const { db, safe } = await browser('Treasury')
    const other = randAddress()
    await addSafe(db, SEPOLIA, other)
    void enqueue({ origin: 'https://app.example', tabId: null }, null, { kind: 'connect', chain: SEPOLIA }).catch(() => {})
    const screen = await draw(DappAskScreen, {})
    // a site's own request: the site bar's steps (#261), the wallet first
    const [ask] = find(screen, (n) => typeof n.type === 'function' && (n.type as { name: string }).name === 'SiteConnectAsk')
    anew(true)
    vi.stubGlobal('document', { getElementById: () => null })
    const asked = await draw(ask.type as (p: unknown) => unknown, ask.props)
    const [steps] = find(asked, (n) => typeof n.type === 'function' && (n.type as { name: string }).name === 'FlowPanel')
    const panel = (steps.type as (p: unknown) => Node)(steps.props)
    const choices = find(panel, (n) => n.props.class === 'choice choice--account').map((c) => ({
      safe: find(c, (n) => n.props['data-testid'] === 'site-bar-choice')[0].props['data-value'],
      name: text(find(c, (n) => n.props.class === 'addr-pic-named__name')[0]),
      // The connect list only knows addresses and names. Neither verifies a quorum.
      cue: find(c, (n) => typeof n.type === 'function' && (n.type as { name: string }).name === 'AddrPic' && n.props.hash === true && (n.props.size ?? 24) === 24).length,
    }))
    // the wallet as the bar and the switcher name it (accountName), no longer "Your wallet"
    expect(choices).toEqual([
      { safe: soloSafe(owner), name: 'Winterlock Wallet', cue: 0 },
      { safe: getAddress(safe), name: 'Treasury', cue: 0 },
      { safe: getAddress(other), name: 'Safe', cue: 0 },
    ])
  })

  it('the batch of calls asked for: its screen “Batch for ” the name', async () => {
    const { safe } = await browser('Treasury')
    expect((await draw(BatchScreen, { chain: SEPOLIA, safe })).props.title).toBe('Batch for Treasury')
  })

  it('Connected sites: a site sees the Safe by its name, its short address after it', async () => {
    vi.stubGlobal('location', { protocol: 'chrome-extension:', host: 'abcdefghijklmnop', hash: '#/' })
    vi.stubGlobal('chrome', { runtime: {} })
    anew(true)
    const { db, safe } = await browser('Treasury')
    await putSetting(db, 'dappSites', [site(safe)])
    const panel = await draw(ConnectedSites, {})
    const [item] = find(panel, (n) => n.type === ConnectedSiteRow)
    const row = ConnectedSiteRow(item.props as never) as unknown as Node
    expect(row.props['data-testid']).toBe('dapp-site')
    expect(text(find(row, (n) => n.type === 'span')[0])).toMatch(/sees Treasury $/)
    expect(find(row, (n) => typeof n.type === 'function' && (n.type as { name: string }).name === 'ShortAddr')[0].props.value).toBe(safe)
  })
})

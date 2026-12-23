// The switcher's pieces (lib/account-menu.ts) and the screen bar's menu (ui.tsx, barActions and
// homeSection): the account's two lines on each network, a team Safe as "Safe: Name" on the toggle
// and its cut, the first three Safes, each always in its place, and "Show all", hiding a Safe and showing it again,
// renaming it, and what each menu holds, in order: on an account's home its section first, with
// Connected sites on a screen of its own (app.tsx, page).

import { readFileSync } from 'node:fs'
import type { VNode } from 'preact'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { FIRST, TEXTS, accountLines, actsOn, barName, explorerUrl, hideSafe, menuParts, renameSafe, safeActions } from '../src/lib/account-menu'
import { networkLogo } from '../src/lib/site-chains'
import { type JoinedSafe, addSafe, joinedSafes, updateSafe } from '../src/lib/safe-list'
import { CHAINS } from '../src/lib/chains'
import { chooseSafe } from '../src/lib/current'
import type { SafeAccount } from '../src/lib/db'
import { soloSafe } from '../src/lib/solo'
import { ConnectedSites } from '../src/screens/dapp-ask'
import { SafeScreen } from '../src/screens/safe-home'
import { CopyAddress, Who, watchesOnly } from '../src/screens/switcher'
import { NETWORKS_STAND_IN, barOrder } from '../src/lib/account-networks'
import { WalletConnectPanel } from '../src/screens/walletconnect'
import { BAR_TEXTS, NetworkMarks, Screen, barActions, homeSection } from '../src/ui'
import { freshDb, randAddress } from './helpers'

const SEPOLIA = 11155111
const owner = randAddress()
const wallet = soloSafe(owner)
const team = (n: number, from = 0): JoinedSafe[] => Array.from({ length: n }, (_, i) => ({ chain: SEPOLIA, safe: randAddress(), at: from + i }))

describe('the account on two lines', () => {
  it('on each network: the name, then the network’s logo and the short address, the network said for a screen reader', () => {
    for (const c of CHAINS) {
      const l = accountLines({ chain: c.id, safe: wallet }, owner)
      expect(l).toEqual({ name: 'Winterlock Wallet', chains: [c.id], said: `${c.name} · ` })
      expect(accountLines({ chain: c.id, safe: randAddress() }, owner)).toMatchObject({ name: 'Safe', chains: [c.id], said: `${c.name} · ` })
    }
  })

  it('on several networks (#195): each network’s logo, their names said in one phrase', () => {
    expect(accountLines({ chain: 1, safe: wallet }, owner, [1, 42161, 8453])).toEqual({ name: 'Winterlock Wallet', chains: [1, 42161, 8453], said: 'Ethereum, Arbitrum One and Base · ' })
    expect(accountLines({ chain: 1, safe: randAddress() }, owner, [1, 42161]).said).toBe('Ethereum and Arbitrum One · ')
  })

  it('the wallet before its first transfer out creates it reads the same: no note, in the tip or for a screen reader', () => {
    expect(accountLines({ chain: SEPOLIA, safe: wallet }, owner)).toEqual({ name: 'Winterlock Wallet', chains: [SEPOLIA], said: 'Sepolia · ' })
    expect(JSON.stringify(TEXTS)).not.toMatch(/created yet|Your wallet/)
  })

  it('a renamed Safe by its name; a team Safe’s address is its second line, not part of its name', () => {
    const safe = randAddress()
    expect(accountLines({ chain: SEPOLIA, safe, name: 'Treasury' }, owner).name).toBe('Treasury')
    expect(accountLines({ chain: SEPOLIA, safe }, owner).name).not.toContain(safe.slice(0, 8))
  })
})

/** A component's tree with every function component called; the elements whose class list has
 * `c`; an element's children; its text. Nothing here renders preact. */
type Node = { type: unknown; props: { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, c: string): Node[] => [...(isNode(n) && String(n.props.class ?? '').split(' ').includes(c) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, c))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

/** A CSS rule of the design system's copy (design/components.css), its declarations. */
const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

describe('the account at hand in the bar', () => {
  const LONG = 'Family savings Safe for the house'

  it('a team Safe reads “Safe: ” and the name given to it, or “Safe” without one; the wallet its name alone', () => {
    const safe = randAddress()
    for (const c of CHAINS) {
      expect(barName({ chain: c.id, safe, name: 'Treasury' }, owner)).toBe('Safe: Treasury')
      expect(barName({ chain: c.id, safe }, owner)).toBe('Safe')
      expect(barName({ chain: c.id, safe: wallet }, owner)).toBe('Winterlock Wallet')
    }
    // whole here, a long one too: the line's CSS cuts it
    expect(barName({ chain: SEPOLIA, safe, name: LONG }, owner)).toBe(`Safe: ${LONG}`)
    expect(TEXTS.teamNamed('Ops')).toBe('Safe: Ops')
  })

  it('the menu’s rows under “Safes” keep the name without “Safe: ”', () => {
    const safe = randAddress()
    expect(accountLines({ chain: SEPOLIA, safe, name: 'Treasury' }, owner).name).toBe('Treasury')
    expect(accountLines({ chain: SEPOLIA, safe }, owner).name).toBe('Safe')
  })

  it('a rename shows on the toggle at once, and an empty name gives back “Safe”', async () => {
    const { db } = await freshDb()
    const safe = randAddress()
    await addSafe(db, SEPOLIA, safe)
    await renameSafe(db, SEPOLIA, safe, 'Treasury fund')
    expect(barName((await joinedSafes(db))[0], owner)).toBe('Safe: Treasury fund')
    await renameSafe(db, SEPOLIA, safe, '  ')
    expect(barName((await joinedSafes(db))[0], owner)).toBe('Safe')
  })

  it('a long name is cut with “…”, the chevron right after it: the name first on its line, cut by the line’s CSS, the chevron never shrunk', () => {
    const safe = randAddress()
    const s = { chain: SEPOLIA, safe, name: LONG }
    const tree = expand(Who({ lines: { ...accountLines(s, owner), name: barName(s, owner) }, address: safe, title: 'switcher__name', chevron: true }))
    const [line] = find(tree, 'switcher__line')
    const parts = kids(line)
    expect(parts.map((p) => (isNode(p) ? p.props.class : p))).toEqual(['switcher__name', 'switcher__chevron'])
    expect(text(parts[0])).toBe(`Safe: ${LONG}`)
    // the line's second line keeps the network's mark and the short address, no signer counts
    expect(text(find(tree, 'switcher__meta')[0])).toBe(`Sepolia · ${safe.slice(0, 8)}…${safe.slice(-6)}`)
    // the cut (design/components.css, 27): the line's first child shrinks and ends in "…"
    const cut = rule('.switcher__line > :first-child')
    for (const d of ['min-width: 0;', 'overflow: hidden;', 'text-overflow: ellipsis;', 'white-space: nowrap;']) expect(cut).toContain(d)
    expect(rule('.switcher__line')).toContain('display: flex;')
    expect(rule('.switcher__chevron')).toContain('flex: none;')
  })
})

describe('the Safes in the menu', () => {
  it(`lists the wallet apart, one row for its networks, then the first ${FIRST} Safes in the order they were added, and the rest under “Show all”`, () => {
    const safes = team(5)
    safes[1].used = 100
    safes[3].used = 50
    const own = [{ chain: SEPOLIA, safe: wallet, at: 0, solo: true }, { chain: 1, safe: wallet, at: 9, solo: true }]
    const p = menuParts([...own, ...safes], owner, { chain: SEPOLIA, safe: safes[0].safe })
    // one row an address (#195, Q63): it opens the network used last, and holds both
    expect(p.wallets).toEqual([{ ...own[1], entries: [own[1], own[0]] }])
    expect(p.first.map((s) => s.safe)).toEqual(safes.slice(0, 3).map((s) => s.safe))
    expect(p.more.map((s) => s.safe)).toEqual(safes.slice(3).map((s) => s.safe))
  })

  it('a Safe the member has on two networks is one row (#195, Q63): it opens the network used last, or the one chosen', () => {
    const safe = randAddress()
    const a: JoinedSafe = { chain: SEPOLIA, safe, at: 1 }
    const b: JoinedSafe = { chain: 421614, safe, at: 2, used: 50 }
    expect(menuParts([a, b], owner, null).first).toEqual([{ ...b, entries: [b, a] }])
    expect(menuParts([a, b], owner, { chain: SEPOLIA, safe }).first).toEqual([{ ...a, entries: [a, b] }])
  })

  it('three or fewer: nothing under “Show all”', () => {
    const p = menuParts(team(FIRST), owner, null)
    expect(p.first).toHaveLength(FIRST)
    expect(p.more).toEqual([])
  })

  it('choosing a Safe moves none: each keeps its place, and a new one goes last (Max, 23 Dec)', async () => {
    const { db } = await freshDb()
    const [a, b, c, d, e] = team(5).map((s) => s.safe)
    for (const s of [a, b, c, d]) await addSafe(db, SEPOLIA, s)
    const order = async (chosen: string) => {
      const p = menuParts(await joinedSafes(db), owner, { chain: SEPOLIA, safe: getAddress(chosen) })
      return [...p.first, ...p.more].map((s) => s.safe)
    }
    const before = await order(a)
    expect(before).toEqual([a, b, c, d])
    let now = Date.now()
    const clock = vi.spyOn(Date, 'now').mockImplementation(() => (now += 1_000))
    for (const s of [d, b, c, a, d]) {
      await chooseSafe(db, SEPOLIA, s)
      expect(await order(s)).toEqual(before)
    }
    // also with a second network of one of them, used last, and once one is renamed
    const l = await joinedSafes(db)
    expect(menuParts([...l, { chain: 84532, safe: b, at: now, used: now }], owner, null).first.map((s) => [s.safe, s.chain])).toEqual([[a, SEPOLIA], [b, 84532], [c, SEPOLIA]])
    await renameSafe(db, SEPOLIA, c, 'Treasury')
    expect(await order(c)).toEqual(before)
    await addSafe(db, SEPOLIA, e)
    await chooseSafe(db, SEPOLIA, e)
    clock.mockRestore()
    expect(await order(e)).toEqual([...before, e])
  })

  it('a Safe is only watched where the signer is on none of the networks it was read on; not said while unread', () => {
    const on = (chain: number, owners: `0x${string}`[]) => ({ chain, threshold: 1, owners })
    expect(watchesOnly([], owner)).toBe(false)
    expect(watchesOnly([on(SEPOLIA, [randAddress()])], owner)).toBe(true)
    expect(watchesOnly([on(SEPOLIA, [randAddress()]), on(1, [randAddress(), owner])], owner)).toBe(false)
  })
})

describe('hiding a Safe and showing it again', () => {
  it('a hidden Safe leaves the first ones, comes back under “Show all” marked hidden, and Show again puts it back', async () => {
    const { db } = await freshDb()
    const safes = team(2, 10)
    for (const s of safes) await addSafe(db, SEPOLIA, s.safe)
    await hideSafe(db, SEPOLIA, safes[0].safe, true)
    let l = await joinedSafes(db)
    expect(l.find((s) => s.safe === safes[0].safe)?.hidden).toBe(true)
    let p = menuParts(l, owner, null)
    expect(p.first.map((s) => s.safe)).toEqual([safes[1].safe])
    expect(p.more.map((s) => [s.safe, s.hidden])).toEqual([[safes[0].safe, true]])
    expect(safeActions(p.more[0])).toEqual(['rename', 'exposure', 'explorer', 'show'])

    await hideSafe(db, SEPOLIA, safes[0].safe, false)
    l = await joinedSafes(db)
    expect(l.find((s) => s.safe === safes[0].safe)).not.toHaveProperty('hidden')
    p = menuParts(l, owner, null)
    expect(p.first).toHaveLength(2)
    expect(p.more).toEqual([])
  })

  it('hidden after the first three: the visible ones first, the hidden last', () => {
    const safes = team(5)
    safes[4].hidden = true
    const p = menuParts(safes, owner, null)
    expect(p.first.map((s) => s.safe)).toEqual([safes[0].safe, safes[1].safe, safes[2].safe])
    expect(p.more.map((s) => s.safe)).toEqual([safes[3].safe, safes[4].safe])
  })
})

describe('renaming a Safe', () => {
  it('keeps the name in the list of Safes, as the address book keeps one, and an empty name gives the Safe its own back', async () => {
    const { db } = await freshDb()
    const safe = randAddress()
    await addSafe(db, SEPOLIA, safe)
    await renameSafe(db, SEPOLIA, safe.toLowerCase() as `0x${string}`, '  Treasury\u0007  fund ')
    let s = (await joinedSafes(db))[0]
    expect(s.name).toBe('Treasury fund')
    expect(accountLines(s, owner).name).toBe('Treasury fund')
    await renameSafe(db, SEPOLIA, safe, 'x'.repeat(80))
    expect((await joinedSafes(db))[0].name).toHaveLength(60)
    await renameSafe(db, SEPOLIA, safe, '   ')
    s = (await joinedSafes(db))[0]
    expect(s).not.toHaveProperty('name')
    expect(accountLines(s, owner).name).toBe('Safe')
  })

  it('a rename and a Safe joined at once both stay', async () => {
    const { db } = await freshDb()
    const [a, b] = [randAddress(), randAddress()]
    await addSafe(db, SEPOLIA, a)
    await Promise.all([renameSafe(db, SEPOLIA, a, 'Ops'), addSafe(db, SEPOLIA, b), updateSafe(db, SEPOLIA, a, { used: 5 })])
    const l = await joinedSafes(db)
    expect(l.map((s) => s.safe)).toEqual([getAddress(a), getAddress(b)])
    expect(l[0]).toMatchObject({ name: 'Ops', used: 5 })
  })

  it('a Safe not in the list is left alone', async () => {
    const { db } = await freshDb()
    await renameSafe(db, SEPOLIA, randAddress(), 'Nobody')
    expect(await joinedSafes(db)).toEqual([])
  })
})

describe('the menus', () => {
  it('the screen bar’s: Settings, Security and Lock now while unlocked, Feedback; over a site’s request Feedback alone', () => {
    const words = (p: Parameters<typeof barActions>[0]) => barActions(p).map((k) => BAR_TEXTS[k])
    expect(words({ unlocked: true, request: false })).toEqual(['Settings', 'Security', 'Lock now', 'Feedback'])
    expect(words({ unlocked: false, request: false })).toEqual(['Settings', 'Feedback'])
    expect(words({ unlocked: true, request: true })).toEqual(['Feedback'])
    expect(BAR_TEXTS.menu).toBe('Menu')
  })

  it('on a team Safe’s home, “This Safe” first: Signers and threshold, Details, Connected sites, Open in Safe’s app, Exposure check', () => {
    const words = (p: Parameters<typeof homeSection>[0]) => {
      const s = homeSection(p)
      return [s.label, s.actions.map((k) => (k === 'exposure' ? TEXTS.exposure : BAR_TEXTS[({ owners: 'owners', details: 'details', sites: 'sites', 'safe-app': 'safeApp' } as const)[k]]))]
    }
    expect(words({ wallet: false, member: true, safeApp: true })).toEqual(['This Safe', ['Signers and threshold', 'Details', 'Connected sites', 'Open in Safe’s app', 'Exposure check']])
    // a network Safe's app doesn't serve: no link to it
    expect(words({ wallet: false, member: true, safeApp: false })).toEqual(['This Safe', ['Signers and threshold', 'Details', 'Connected sites', 'Exposure check']])
    // the member's Winterlock signer not one of its signers yet: nothing to change there
    expect(words({ wallet: false, member: false, safeApp: true })).toEqual(['This Safe', ['Details', 'Connected sites', 'Open in Safe’s app', 'Exposure check']])
  })

  it('on the wallet’s home, “This wallet”: Details, then Connected sites, no link to Safe’s app', () => {
    for (const safeApp of [true, false])
      for (const member of [true, false]) expect(homeSection({ wallet: true, member, safeApp })).toEqual({ label: 'This wallet', actions: ['details', 'sites'] })
  })

  it('Connected sites opens a screen of its own at /safe/<chain>/<safe>/sites, with what Home’s fold held; Home has no fold', () => {
    const dev = {} as SafeAccount
    const safe = randAddress()
    const sites = page(`/safe/${SEPOLIA}/${safe}/sites`, dev) as VNode<{ chain: number; safe: string }>
    expect(sites.props).toMatchObject({ chain: SEPOLIA, safe })
    // the screen it draws: "Connected sites", back to the Safe's home, the fold's test id kept
    const screen = (sites.type as (p: unknown) => VNode<Record<string, unknown>>)(sites.props)
    expect(screen.type).toBe(Screen)
    expect(screen.props).toMatchObject({ title: 'Connected sites', back: `/safe/${SEPOLIA}/${safe}`, testid: 'home-sites' })
    // the sites connected through the extension, for this Safe, then the dapps through WalletConnect
    const body = [screen.props.children].flat() as VNode<Record<string, unknown>>[]
    expect(body.map((c) => c.type)).toEqual([ConnectedSites, WalletConnectPanel])
    expect(body[0].props.here).toEqual({ chain: SEPOLIA, safe })
    // the Safe's home is its screen alone, nothing after it
    const home = page(`/safe/${SEPOLIA}/${safe}`, dev) as VNode<Record<string, unknown>>
    const drawn = (home.type as (p: unknown) => VNode<Record<string, unknown>>)(home.props)
    expect(drawn.type).toBe(SafeScreen)
    expect(drawn.props.children).toBeUndefined()
  })

  it('an action that opens a new tab ends with the new tab’s mark from the sprite, in place of “↗”, which none of the faces has', () => {
    expect(readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')).toContain('<symbol id="nav-external" viewBox="0 0 24 24">')
    expect(rule('.menu__external')).toContain('width: var(--space-4)')
    expect(readFileSync(new URL('../src/ui.tsx', import.meta.url), 'utf8')).not.toContain('↗')
  })

  it('a Safe’s own: Rename, Exposure check (Max, 22 Dec: its address is copied from its row), View on the explorer, Hide from this list, in that order', () => {
    const labels = { rename: TEXTS.rename, exposure: TEXTS.exposure, explorer: TEXTS.explorer, hide: TEXTS.hide, show: TEXTS.show }
    expect(safeActions({ chain: SEPOLIA }).map((a) => labels[a])).toEqual(['Rename', 'Exposure check', 'View on the explorer', 'Hide from this list'])
    expect(safeActions({ chain: SEPOLIA, hidden: true }).map((a) => labels[a])).toEqual(['Rename', 'Exposure check', 'View on the explorer', 'Show again'])
    expect(TEXTS.options('Treasury')).toBe('Options for Treasury')
  })

  it('the explorer’s page of the Safe on its chain', () => {
    const safe = randAddress()
    expect(explorerUrl(SEPOLIA, safe)).toBe(`https://sepolia.etherscan.io/address/${safe}`)
    expect(explorerUrl(1, safe)).toBe(`https://etherscan.io/address/${safe}`)
  })
})

describe('the indicator on top (#195)', () => {
  it('the network a screen under an account acts on; on its home and elsewhere none, so every network it is on shows', () => {
    const safe = getAddress(randAddress())
    expect(actsOn(`#/safe/42161/${safe}/owners`)).toBe(42161)
    expect(actsOn(`#/safe/1/${safe}/token/native`)).toBe(1)
    expect(actsOn(`#/safe/8453/${safe}/tx/0x12`)).toBe(8453)
    for (const home of [`#/safe/1/${safe}`, '#/', '#', '', '#/owner', '#/settings']) expect(actsOn(home), home).toBeNull()
    // Activity lists every network the account is on, as its home shows them
    expect(actsOn(`#/safe/1/${safe}/activity`)).toBeNull()
  })

  it('the account’s second line: each network’s logo, a third under the one before, Ethereum first and on top (Q301), their names in its tip in that order and for a screen reader in the build’s', () => {
    const tree = expand(Who({ lines: accountLines({ chain: 1, safe: wallet }, owner, [1, 42161, 8453]), address: wallet, title: 'switcher__name' }))
    const [meta] = find(tree, 'switcher__meta')
    const [stack] = find(meta, 'net-marks')
    const props = stack.props as Record<string, unknown>
    expect([props['aria-hidden'], props.class, props.title]).toEqual(['true', 'net-marks net-marks--first-on-top', 'Ethereum, Base and Arbitrum One'])
    const logos = kids(stack) as Node[]
    expect(logos.map((l) => [l.type, l.props.class, (l.props as { src?: string }).src])).toEqual([1, 8453, 42161].map((c) => ['img', 'net-logo', networkLogo(c)]))
    expect(text(meta)).toBe(`Ethereum, Arbitrum One and Base · ${wallet.slice(0, 8)}…${wallet.slice(-6)}`)
    // the rule: each a third over the one before, ringed in the ground
    expect(rule('.net-marks > :is(.net-logo, .net-mark) + :is(.net-logo, .net-mark)')).toContain('margin-inline-start: calc(var(--net-mark) / -3);')
    expect(rule('.net-marks > :is(.net-logo, .net-mark)')).toContain('box-shadow: 0 0 0 var(--rule-w) var(--surface);')
  })

  it('the bar’s stack (Max, 18 Dec): Ethereum first and on top, then Base, then Arbitrum One, its tip in that order; the menu’s rows the same (Q301)', () => {
    const tree = expand(CopyAddress({ address: wallet, chains: [1, 42161, 8453], done: false, copy: () => {} }))
    const [stack] = find(tree, 'net-marks')
    const props = stack.props as Record<string, unknown>
    expect([props.class, props.title, props['data-chains']]).toEqual(['net-marks net-marks--first-on-top', 'Ethereum, Base and Arbitrum One', '1 8453 42161'])
    expect((kids(stack) as Node[]).map((l) => (l.props as { src?: string }).src)).toEqual([1, 8453, 42161].map(networkLogo))
    // the first on top, each under the one before it, in the design copy
    expect(rule('.net-marks--first-on-top > :nth-child(1)')).toContain('z-index: 3;')
    expect(rule('.net-marks--first-on-top > :nth-child(2)')).toContain('z-index: 2;')
    expect(rule('.net-marks--first-on-top > :nth-child(3)')).toContain('z-index: 1;')
    expect(rule('.net-marks--first-on-top')).toContain('isolation: isolate;')
    // a menu row (Who without the copy) the same, beside its address (Max, Q301: "the three network
    // icons displayed next to the address")
    const row = find(expand(Who({ lines: accountLines({ chain: 1, safe: wallet }, owner, [1, 42161, 8453]), address: wallet, title: 'switcher__name' })), 'net-marks')[0]
    expect([row.props.class, (row.props as Record<string, unknown>).title]).toEqual(['net-marks net-marks--first-on-top', 'Ethereum, Base and Arbitrum One'])
    // a stack beside no address (Activity's line) keeps the order given, each over the one before
    const away = find(expand(NetworkMarks({ chains: [1, 42161, 8453] })), 'net-marks')[0]
    expect([away.props.class, (away.props as Record<string, unknown>).title]).toEqual(['net-marks', 'Ethereum, Arbitrum One and Base'])
  })

  it('the bar’s order: Ethereum, Base, Arbitrum One, each test network as the one it tests, as each shows; any other after them in the order given', () => {
    expect(barOrder([1, 42161, 8453])).toEqual([1, 8453, 42161])
    expect(barOrder([SEPOLIA, 421614, 84532])).toEqual([SEPOLIA, 84532, 421614])
    expect(barOrder([42161, 1])).toEqual([1, 42161])
    expect(barOrder([31337, 42161, 1])).toEqual([1, 42161, 31337])
    // the play page's stand-in: its chain shows as Ethereum
    NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: 31337, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })
    try {
      expect(barOrder([31337, 42161, 8453])).toEqual([31337, 8453, 42161])
    } finally {
      NETWORKS_STAND_IN.length = 0
    }
  })

  it('a test network, which has no logo, keeps its mark; one network alone stands without the stack', () => {
    const tree = expand(Who({ lines: accountLines({ chain: SEPOLIA, safe: wallet }, owner), address: wallet, title: 'switcher__name' }))
    expect(find(tree, 'net-marks')).toHaveLength(0)
    const [mark] = find(tree, 'net-mark')
    expect([mark.props.class, (mark.props as { title?: string }).title]).toEqual(['net-mark net-mark--sepolia', 'Sepolia'])
  })
})

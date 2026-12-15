// The site bar (screens/site-bar.tsx, #181), one row since 15 Dec: what it says of the site in the
// active tab (the host as the browser gives it, its subdomains cut at their start and its registrable
// domain never, the icon in four looks), connected (the mark, Details, Disconnect) or not (Connect);
// Details (the account the site sees, a link where it isn't the one on screen, Q36; Switch account);
// the connect steps (the wallet, the network, what the site gets); the screens it stands on. And the
// trust it carries: the origin comes from the browser only, Connect grants exactly that origin and
// tells its page, Disconnect revokes it, and the bar never shows a name the page gives. Its look in
// the design system's copy (design/components.css, 48).

import { readFileSync } from 'node:fs'
import { type Address, getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { addSafe, joinedSafes } from '../src/lib/admin-join'
import { renameSafe } from '../src/lib/account-menu'
import { DAPP, type Site, answer, asks, connectSite, disconnect, enqueue, grantSite, moveSite, rpcError, sites, watchSites } from '../src/lib/dapp-ext'
import type { AdminDeviceRecord } from '../src/lib/db'
import type { Env } from '../src/lib/flows'
import { HERE, activeSite, startSiteHere } from '../src/lib/site-here'
import { suffixesOf } from '../src/lib/site-name'
import { soloSafe } from '../src/lib/solo'
import { type BarActions, type BarSite, type Flow, type Open, SiteBarView, TEXTS, accountOnScreen, barAccount, barChoices, barSite, chainFor, connectFromBar, hostOf, siteBarShown } from '../src/screens/site-bar'
import { siteBarIn } from '../src/ui'
import { freshDb, randAddress } from './helpers'

const SEPOLIA = 11155111
const SITE = 'https://app.uniswap.org'
const owner = getAddress(randAddress())
const wallet = soloSafe(owner)
const LIST = suffixesOf(readFileSync(new URL('../src/data/public-suffix-list.txt', import.meta.url), 'utf8'))

/** A component's tree with every function component called; the elements whose class list has
 * `c`; an element's children; its text. Nothing here renders preact. */
type Node = { type: unknown; props: Record<string, any> & { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false && c !== '') : [])
const find = (n: unknown, c: string): Node[] => [...(isNode(n) && String(n.props.class ?? '').split(' ').includes(c) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, c))]
const byTestid = (n: unknown, t: string): Node[] => [...(isNode(n) && n.props['data-testid'] === t ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => byTestid(x, t))]
const byType = (n: unknown, t: string): Node[] => [...(isNode(n) && n.type === t ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => byType(x, t))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
/** What shows: the text without the words for a screen reader alone. */
const shown = (n: unknown): string => (isNode(n) && String(n.props.class ?? '').split(' ').includes('sr-only') ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(shown).join('') : kids(n).map(shown).join(''))

/** A CSS rule of the design system's copy (design/components.css, tokens.css), its declarations. */
const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

const site = (safe: string, origin = SITE, chain = SEPOLIA): Site => ({ origin, chain, safe: getAddress(safe), at: 1 })
const noop: BarActions = { toggle() {}, disconnect() {}, connect() {}, switchAccount() {}, pick() {}, pickChain() {}, next() {}, back() {}, grant() {}, iconFailed() {} }

afterEach(() => {
  delete (globalThis as any).chrome
  delete (globalThis as any).location
})

describe('what the bar says of the site', () => {
  it('the host alone: no scheme, no path, the port where there is one; an IDN in punycode', () => {
    expect(hostOf('https://app.uniswap.org')).toBe('app.uniswap.org')
    expect(hostOf('http://localhost:5173')).toBe('localhost:5173')
    // a host in other scripts as the browser gives it, in punycode: a Cyrillic "а" for a Latin one shows
    expect(hostOf('https://xn--pple-43d.com')).toBe('xn--pple-43d.com')
    expect(hostOf('not an origin')).toBe('not an origin')
    expect(barSite('https://xn--pple-43d.com', null, LIST).parts).toEqual({ sub: '', domain: 'xn--pple-43d.com' })
  })

  it('the host in two parts: the subdomains, which may be cut, and the registrable domain, which never is', () => {
    expect(barSite(SITE, null, LIST)).toEqual({ origin: SITE, host: 'app.uniswap.org', parts: { sub: 'app.', domain: 'uniswap.org' }, account: null })
    // a lookalike's real ending is its registrable domain
    expect(barSite('https://uniswap.org.claim-rewards.example', null, LIST).parts).toEqual({ sub: 'uniswap.org.', domain: 'claim-rewards.example' })
    // before the list is read, nothing is cut
    expect(barSite('https://uniswap.org.claim-rewards.example', null, null).parts).toEqual({ sub: '', domain: 'uniswap.org.claim-rewards.example' })
  })

  it('the account as the switcher names it, the network by its mark and name; the member’s own wallet takes the badge', () => {
    const team = randAddress()
    expect(barAccount(site(wallet), owner, undefined, { chain: SEPOLIA, safe: wallet })).toEqual({
      chain: SEPOLIA,
      safe: getAddress(wallet),
      name: 'Winterlock Wallet',
      network: 'Sepolia',
      mark: 'sepolia',
      own: true,
      other: false,
    })
    expect(barAccount(site(team), owner, 'Treasury', null)).toMatchObject({ name: 'Safe: Treasury', own: false })
    expect(barAccount(site(team), owner, undefined, null).name).toBe('Safe')
  })

  it('another account than the one on screen: the line opens that account (Q36); the same in other letters is the same', () => {
    const team = randAddress()
    expect(barAccount(site(team), owner, undefined, { chain: SEPOLIA, safe: wallet }).other).toBe(true)
    expect(barAccount(site(team), owner, undefined, { chain: SEPOLIA, safe: getAddress(team.toLowerCase()) }).other).toBe(false)
    // the same address on another network is another account
    expect(barAccount(site(team), owner, undefined, { chain: 1, safe: team }).other).toBe(true)
    // none chosen: the site's account isn't on screen
    expect(barAccount(site(team), owner, undefined, null).other).toBe(true)
  })

  it('the account on screen: the one a Safe’s screens are for, else the one chosen', () => {
    const a = randAddress()
    const chosen = { chain: SEPOLIA, safe: wallet }
    expect(accountOnScreen(`#/safe/1/${a.toLowerCase()}`, chosen)).toEqual({ chain: 1, safe: getAddress(a) })
    expect(accountOnScreen(`#/safe/${SEPOLIA}/${a}/activity`, chosen)).toEqual({ chain: SEPOLIA, safe: getAddress(a) })
    for (const hash of ['', '#/', '#/settings', '#/owner', `#/safe/${SEPOLIA}/0x12`]) expect(accountOnScreen(hash, chosen), hash).toBe(chosen)
  })
})

describe('where it stands', () => {
  it('never over a site’s request, on the join screens, or where the screen’s foot is its purpose: a transaction, Send and its review, the batch', () => {
    const a = randAddress()
    for (const hash of ['#/dapp', '#/join', '#/join/first', `#/join/${a}/${SEPOLIA}`, `#/safe/${SEPOLIA}/${a}/tx/0x${'ab'.repeat(32)}`, `#/safe/${SEPOLIA}/${a}/send`, `#/safe/${SEPOLIA}/${a}/send/token/native`, `#/safe/${SEPOLIA}/${a}/send/3/0x${'cd'.repeat(32)}`, `#/safe/${SEPOLIA}/${a}/batch`])
      expect(siteBarShown(hash), hash).toBe(false)
    for (const hash of ['', '#/', `#/safe/${SEPOLIA}/${a}`, `#/safe/${SEPOLIA}/${a}/activity`, `#/safe/${SEPOLIA}/${a}/receive`, `#/safe/${SEPOLIA}/${a}/token/native`, `#/safe/${SEPOLIA}/${a}/sites`, `#/safe/${SEPOLIA}/${a}/owners`, '#/settings', '#/owner', '#/joined'])
      expect(siteBarShown(hash), hash).toBe(true)
  })

  it('on top, wherever the app puts it, but not on a screen with a foot of its own; no slot before setup', () => {
    expect(siteBarIn({ bar: null }, false)).toBe(true)
    expect(siteBarIn({ bar: null }, true)).toBe(false)
    expect(siteBarIn(null, false)).toBe(false)
  })
})

describe('the bar', () => {
  const connected = (s: Partial<ReturnType<typeof barAccount>> = {}, origin = SITE): BarSite => barSite(origin, { ...barAccount(site(wallet, origin), owner, undefined, { chain: SEPOLIA, safe: wallet }), ...s }, LIST)
  const view = (s: BarSite, o: { open?: Open; flow?: Flow | null; icon?: string | null; look?: 'colour' | 'grey' | 'tint' | 'letter'; on?: Partial<BarActions> } = {}) =>
    expand(SiteBarView({ site: s, look: o.look ?? 'colour', icon: o.icon === undefined ? 'data:image/png;base64,AAAA' : o.icon, open: o.open ?? null, flow: o.flow ?? null, owner, onScreen: { chain: SEPOLIA, safe: wallet }, on: { ...noop, ...o.on } })) as Node

  it('connected, one row: the icon, the host in its two parts with the whole origin in its title, the mark, Details and Disconnect; nothing open', () => {
    const tree = view(connected())
    expect(tree.type).toBe('section')
    expect(tree.props.class).toBe('site-bar stratum--night stratum--grain')
    expect([tree.props['aria-label'], tree.props['data-origin'], tree.props['data-connected']]).toEqual([TEXTS.region, SITE, 'yes'])
    const [row] = find(tree, 'site-bar__row')
    expect(shown(row)).toBe('app.uniswap.org')
    expect(text(row)).toBe('app.uniswap.org, connected')
    const [host] = byTestid(tree, 'site-bar-host')
    expect([host.props.title, text(host)]).toEqual([SITE, 'app.uniswap.org'])
    // the subdomains a left-to-right isolate in the box that cuts them at their start
    const [sub] = find(host, 'site-bar__sub')
    expect([(kids(sub)[0] as Node).type, (kids(sub)[0] as Node).props.dir, text(sub)]).toEqual(['bdi', 'ltr', 'app.'])
    expect(text(find(host, 'site-bar__domain')[0])).toBe('uniswap.org')
    expect(byTestid(tree, 'site-bar-mark')).toHaveLength(1)
    const [more] = byTestid(tree, 'site-bar-expand')
    expect([more.type, more.props.class, more.props['aria-expanded'], more.props['aria-label'], more.props.title]).toEqual(['button', 'menu-button site-bar__expand', 'false', 'Details of app.uniswap.org', 'Details'])
    const [off] = byTestid(tree, 'site-bar-disconnect')
    expect([off.type, off.props.class, off.props['aria-label'], off.props.title]).toEqual(['button', 'menu-button site-bar__disconnect', 'Disconnect app.uniswap.org', 'Disconnect'])
    expect(byType(off, 'use')[0].props.href).toMatch(/#site-disconnect$/)
    expect(byTestid(tree, 'site-bar-connect')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-panel')).toHaveLength(0)
  })

  it('a host with no subdomain shows whole; a long one keeps its registrable domain apart from the subdomains the CSS cuts', () => {
    const plain = view(connected({}, 'https://uniswap.org'))
    expect(find(plain, 'site-bar__sub')).toHaveLength(0)
    const long = view(connected({}, 'https://app.example.org.claim-rewards.example'))
    expect(text(find(long, 'site-bar__sub')[0])).toBe('app.example.org.')
    expect(text(find(long, 'site-bar__domain')[0])).toBe('claim-rewards.example')
  })

  it('Details, one tap: the account the site sees, its picture with the badge, its name and the network; Switch account', () => {
    const toggle = vi.fn()
    const switchAccount = vi.fn()
    const tree = view(connected(), { open: 'details', on: { toggle, switchAccount } })
    expect(tree.props['data-open']).toBe('details')
    expect(byTestid(tree, 'site-bar-expand')[0].props['aria-expanded']).toBe('true')
    byTestid(tree, 'site-bar-expand')[0].props.onClick()
    expect(toggle).toHaveBeenCalledTimes(1)
    const [panel] = byTestid(tree, 'site-bar-panel')
    expect([panel.props.id, byTestid(tree, 'site-bar-expand')[0].props['aria-controls']]).toEqual(['site-bar-panel', 'site-bar-panel'])
    const [account] = byTestid(panel, 'site-bar-account')
    expect([account.type, account.props['data-other']]).toEqual(['p', 'no'])
    expect(shown(account)).toBe('Winterlock Wallet·Sepolia')
    expect(text(account)).toBe('Sees Winterlock Wallet· on Sepolia, signs with hash-based keys')
    expect(byTestid(account, 'addr-pic').map((p) => p.props['data-size'])).toEqual([24])
    expect(byTestid(account, 'addr-cue')).toHaveLength(1)
    expect(byTestid(account, 'net-mark').map((m) => [m.props['data-mark'], m.props.title])).toEqual([['sepolia', 'Sepolia']])
    const [sw] = byTestid(panel, 'site-bar-switch')
    expect(text(sw)).toBe('Switch account')
    sw.props.onClick()
    expect(switchAccount).toHaveBeenCalledTimes(1)
  })

  it('Details of a team Safe’s site: no badge; another account’s line is a link to its home, with a chevron', () => {
    const team = getAddress(randAddress())
    const tree = view(connected({ safe: team, name: 'Safe: Treasury', own: false, other: true }), { open: 'details' })
    const [account] = byTestid(tree, 'site-bar-account')
    expect([account.type, account.props.href, account.props['data-other']]).toEqual(['a', `#/safe/${SEPOLIA}/${team}`, 'yes'])
    expect(byTestid(account, 'addr-cue')).toHaveLength(0)
    expect(find(account, 'site-bar__chevron')).toHaveLength(1)
    expect(text(account)).toBe('Sees Safe: Treasury· on Sepolia. Switch to it')
  })

  it('Disconnect, one tap', () => {
    const off = vi.fn()
    byTestid(view(connected(), { on: { disconnect: off } }), 'site-bar-disconnect')[0].props.onClick()
    expect(off).toHaveBeenCalledTimes(1)
  })

  it('a site that isn’t connected: its icon and host, no mark, and Connect in the buttons’ place; Cancel while the steps are open', () => {
    const connect = vi.fn()
    const tree = view(barSite(SITE, null, LIST), { on: { connect } })
    expect(tree.props['data-connected']).toBe('no')
    expect(text(find(tree, 'site-bar__row')[0])).toBe('app.uniswap.orgConnect')
    expect(byTestid(tree, 'site-bar-mark')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-disconnect')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-expand')).toHaveLength(0)
    const [c] = byTestid(tree, 'site-bar-connect')
    expect([c.props.class, c.props['aria-expanded'], c.props['aria-label'], text(c)]).toEqual(['btn btn--secondary site-bar__connect', 'false', 'Connect app.uniswap.org', 'Connect'])
    c.props.onClick()
    expect(connect).toHaveBeenCalledTimes(1)
    const open = view(barSite(SITE, null, LIST), { open: 'wallet', flow: { choices: null, pick: null, chain: null, busy: false, error: null } })
    const [cancel] = byTestid(open, 'site-bar-connect')
    expect([cancel.props['aria-expanded'], cancel.props['aria-label'], text(cancel)]).toEqual(['true', 'Cancel connecting app.uniswap.org', 'Cancel'])
    expect(text(byTestid(open, 'site-bar-panel')[0])).toBe(TEXTS.reading)
  })

  it('the icon in four looks: the favicon in full colour, grey or tinted (the duotone’s filter in the bar), or a letter disc, also where there is no favicon', () => {
    for (const look of ['colour', 'grey', 'tint'] as const) {
      const tree = view(connected(), { look })
      const [i] = byTestid(tree, 'site-icon')
      expect([i.props.class, i.props['aria-hidden'], byType(i, 'img')[0].props.src, byType(i, 'img')[0].props.alt]).toEqual([`site-icon site-icon--${look}`, 'true', 'data:image/png;base64,AAAA', ''])
      expect(byType(tree, 'filter').map((f) => f.props.id)).toEqual(look === 'tint' ? ['site-icon-duotone'] : [])
    }
    for (const [look, icon] of [['letter', 'data:image/png;base64,AAAA'], ['colour', null]] as const) {
      const [i] = byTestid(view(connected(), { look, icon }), 'site-icon')
      // the registrable domain's first letter, never a name the page gives
      expect([i.props.class, text(i), byType(i, 'img')]).toEqual(['site-icon site-icon--letter', 'U', []])
    }
    // an icon that doesn't load gives way to the letter
    const iconFailed = vi.fn()
    byType(view(connected(), { on: { iconFailed } }), 'img')[0].props.onError()
    expect(iconFailed).toHaveBeenCalledTimes(1)
  })
})

describe('connecting from the bar: the wallet, the network, what the site gets', () => {
  const team = getAddress(randAddress())
  const choices = barChoices(
    [
      { chain: SEPOLIA, safe: team, at: 1, name: 'Treasury' },
      { chain: SEPOLIA, safe: wallet, at: 2, solo: true },
    ],
    owner,
    [SEPOLIA],
  )
  const flow = (o: Partial<Flow> = {}): Flow => ({ choices, pick: wallet, chain: SEPOLIA, busy: false, error: null, ...o })
  const step = (open: Open, f: Flow, on: Partial<BarActions> = {}) =>
    expand(SiteBarView({ site: barSite(SITE, null, LIST), look: 'colour', icon: null, open, flow: f, owner, onScreen: { chain: SEPOLIA, safe: wallet }, on: { ...noop, ...on } })) as Node

  it('the accounts: the Winterlock Wallet first, on every network, then each team Safe once on the networks it was added on; hidden ones and other networks left out', () => {
    expect(choices).toEqual([
      { safe: wallet, wallet: true, name: undefined, chains: [SEPOLIA] },
      { safe: team, wallet: false, name: 'Treasury', chains: [SEPOLIA] },
    ])
    const both = barChoices(
      [
        { chain: 1, safe: team, at: 1 },
        { chain: SEPOLIA, safe: team.toLowerCase() as Address, at: 2 },
        { chain: SEPOLIA, safe: randAddress(), at: 3, hidden: true },
        { chain: 5, safe: randAddress(), at: 4 },
      ],
      owner,
      [SEPOLIA, 1],
    )
    expect(both.map((c) => [c.safe, c.chains])).toEqual([
      [wallet, [SEPOLIA, 1]],
      [team, [1, SEPOLIA]],
    ])
    // the network a step stands on: the one asked for where the account is on it, else its first
    expect([chainFor(both[1], SEPOLIA), chainFor(both[1], 10), chainFor(undefined, SEPOLIA)]).toEqual([SEPOLIA, 1, null])
  })

  it('1, the wallet: a radio for each account, the one picked checked; Next', () => {
    const pick = vi.fn()
    const next = vi.fn()
    const tree = step('wallet', flow(), { pick, next })
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('Choose a wallet')
    const radios = byTestid(tree, 'site-bar-choice')
    expect(radios.map((r) => [r.props.type, r.props['data-value'], r.props.checked])).toEqual([
      ['radio', wallet, true],
      ['radio', team, false],
    ])
    expect(byType(tree, 'fieldset')[0].props['aria-labelledby']).toBe('site-bar-title')
    radios[1].props.onChange()
    expect(pick).toHaveBeenCalledWith(team)
    byTestid(tree, 'site-bar-next')[0].props.onClick()
    expect(next).toHaveBeenCalledTimes(1)
    expect(byTestid(tree, 'site-bar-back')).toHaveLength(0)
    // one account: its row, no radio
    const one = step('wallet', flow({ choices: choices.slice(0, 1) }))
    expect(byType(one, 'input')).toHaveLength(0)
    expect(byTestid(one, 'site-bar-choice').map((c) => [c.type, c.props['data-picked']])).toEqual([['p', 'yes']])
  })

  it('2, the network: the picked account’s networks, one as its row, more as radios; Next and Back', () => {
    const back = vi.fn()
    const tree = step('network', flow(), { back })
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('Choose a network')
    expect(byTestid(tree, 'site-bar-chain').map((c) => [c.type, c.props['data-value'], shown(c)])).toEqual([['p', String(SEPOLIA), 'Sepolia']])
    byTestid(tree, 'site-bar-back')[0].props.onClick()
    expect(back).toHaveBeenCalledTimes(1)
    const pickChain = vi.fn()
    const two = step('network', flow({ choices: [{ ...choices[0], chains: [SEPOLIA, 1] }], chain: 1 }), { pickChain })
    const radios = byTestid(two, 'site-bar-chain')
    expect(radios.map((r) => [r.props.type, r.props['data-value'], r.props.checked])).toEqual([
      ['radio', String(SEPOLIA), false],
      ['radio', '1', true],
    ])
    radios[0].props.onChange()
    expect(pickChain).toHaveBeenCalledWith(SEPOLIA)
  })

  it('3, what the site gets: the account and network as the account’s line shows them, Max’s words, Connect and Back; busy, the buttons wait; an error shows', () => {
    const grant = vi.fn()
    const tree = step('gets', flow({ pick: team }), { grant })
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('What the site gets')
    expect(shown(byTestid(tree, 'site-bar-account')[0])).toBe('Safe: Treasury·Sepolia')
    expect(text(byTestid(tree, 'site-bar-gets')[0])).toBe('Sees this account’s address and balances. Asks you before anything is signed or sent.')
    const [go] = byTestid(tree, 'site-bar-grant')
    expect([text(go), go.props.class, go.props.disabled]).toEqual(['Connect', 'btn btn--primary', false])
    go.props.onClick()
    expect(grant).toHaveBeenCalledTimes(1)
    const busy = step('gets', flow({ busy: true, error: TEXTS.moved }))
    expect([byTestid(busy, 'site-bar-grant')[0].props.disabled, byTestid(busy, 'site-bar-back')[0].props.disabled]).toEqual([true, true])
    expect(text(byTestid(busy, 'error')[0])).toBe(TEXTS.moved)
  })
})

/** The side panel in window 1, its active tab 7 on `origin` as the browser names it, with the
 * content script that says "here" when asked, adding `say` to its message as a page might; each
 * sender is the browser's. Tab 7's page runs content.js and inpage.js, its requests answered by the
 * panel (dapp-ext.ts, answer); the provider's events are kept in `events`. */
async function panelWithPage(db: IDBDatabase, origin: string, say: object = {}) {
  type L = (...a: any[]) => unknown
  const ev = () => {
    const ls = new Set<L>()
    return { ls, addListener: (f: L) => void ls.add(f), removeListener: (f: L) => void ls.delete(f), fire: (...a: unknown[]) => [...ls].map((f) => f(...a)) }
  }
  const panelMessages = ev()
  const pageMessages = ev()
  const env = { db } as unknown as Env
  const dev = { owner } as unknown as AdminDeviceRecord
  const sender = { tab: { id: 7, windowId: 1 }, frameId: 0, origin, url: `${origin}/swap?from=page` }
  // the page: content.js and inpage.js on one window, as the browser runs them
  const win: any = {
    listeners: {} as Record<string, L[]>,
    addEventListener: (t: string, f: L) => (win.listeners[t] ??= []).push(f),
    postMessage: (data: unknown) => queueMicrotask(() => (win.listeners.message ?? []).forEach((f: L) => f({ source: win, data }))),
    dispatchEvent: (e: { type: string; detail?: { provider: unknown } }) => {
      if (e.type === 'eip6963:announceProvider') win.provider = e.detail!.provider
      return true
    },
  }
  const pageApi = {
    runtime: {
      onMessage: pageMessages,
      sendMessage: async (m: { type: string; method?: string; params?: unknown }) => {
        if (m.type === HERE) return void panelMessages.fire({ ...m, ...say }, sender, () => {})
        if (m.type !== DAPP) return undefined
        return answer(env, dev, origin, 7, m.method!, m.params).then(
          (result) => ({ result }),
          (e) => ({ error: rpcError(e) }),
        )
      },
    },
  }
  class CustomEvent {
    constructor(
      readonly type: string,
      init?: { detail?: unknown },
    ) {
      Object.assign(this, init)
    }
  }
  const read = (f: string) => readFileSync(new URL(`../extension/${f}`, import.meta.url), 'utf8')
  new Function('window', 'location', 'CustomEvent', 'crypto', read('inpage.js'))(win, { origin }, CustomEvent, crypto)
  new Function('globalThis', 'chrome', 'window', 'document', 'location', 'addEventListener', read('content.js'))({}, pageApi, win, { addEventListener() {} }, { origin }, win.addEventListener)
  // the panel
  ;(globalThis as any).location = { protocol: 'chrome-extension:', hash: '#/' }
  ;(globalThis as any).chrome = {
    runtime: { onMessage: panelMessages },
    tabs: {
      getCurrent: async () => undefined,
      query: async () => [{ id: 7, windowId: 1, active: true }],
      sendMessage: async (id: number, m: unknown) => {
        if (id === 7) pageMessages.fire(m, {}, () => {})
      },
      onActivated: ev(),
      onUpdated: ev(),
      onRemoved: ev(),
    },
    windows: { getCurrent: async () => ({ id: 1 }) },
  }
  const stop = await startSiteHere()
  await vi.waitFor(() => expect(activeSite()).toBe(origin))
  const events: [string, unknown][] = []
  for (const e of ['connect', 'accountsChanged', 'chainChanged']) win.provider.on(e, (x: unknown) => events.push([e, x]))
  return { stop, events, provider: win.provider }
}

describe('the trust it carries', () => {
  it('the site is the browser’s word for the tab: what the page says of itself names nothing, and the bar shows the host from the origin alone', async () => {
    const { db } = await freshDb()
    const p = await panelWithPage(db, SITE, { origin: 'https://app.uniswap.org.evil.example', name: 'Uniswap', host: 'uniswap.org', title: 'Uniswap' })
    expect(activeSite()).toBe(SITE)
    const tree = expand(SiteBarView({ site: barSite(activeSite()!, null, LIST), look: 'colour', icon: null, open: null, flow: null, owner, onScreen: null, on: noop }))
    expect(text(tree)).toBe('Uapp.uniswap.orgConnect')
    expect(JSON.stringify(tree)).not.toMatch(/evil|Uniswap/)
    p.stop()
  })

  it('Connect grants exactly the origin the browser gave for the tab, and its page hears accountsChanged with the account; a tab that shows another site by then gets nothing', async () => {
    const { db } = await freshDb()
    const p = await panelWithPage(db, SITE)
    expect(await p.provider.request({ method: 'eth_accounts' })).toEqual([])
    await connectFromBar(db, owner, SITE, SEPOLIA, wallet)
    expect(await sites(db)).toEqual([{ origin: SITE, chain: SEPOLIA, safe: getAddress(wallet), at: expect.any(Number) }])
    // the member's own wallet joins the switcher's list on that network
    expect((await joinedSafes(db)).map((s) => [s.chain, s.safe, s.solo])).toEqual([[SEPOLIA, getAddress(wallet), true]])
    await vi.waitFor(() => expect(p.events.at(-1)).toEqual(['accountsChanged', [getAddress(wallet)]]))
    expect(await p.provider.request({ method: 'eth_accounts' })).toEqual([getAddress(wallet)])
    // the steps were for another site than the tab shows now: refused, nothing granted
    await expect(connectFromBar(db, owner, 'https://other.example', SEPOLIA, wallet)).rejects.toThrow(TEXTS.moved)
    expect((await sites(db)).map((s) => s.origin)).toEqual([SITE])
    p.stop()
  })

  it('Switch account: the site sees the other account from then on, and its page hears it', async () => {
    const { db } = await freshDb()
    const team = getAddress(randAddress())
    await addSafe(db, SEPOLIA, team)
    const p = await panelWithPage(db, SITE)
    await connectFromBar(db, owner, SITE, SEPOLIA, wallet)
    await connectFromBar(db, owner, SITE, SEPOLIA, team)
    expect((await sites(db)).map((s) => [s.origin, s.safe])).toEqual([[SITE, team]])
    await vi.waitFor(() => expect(p.events.at(-1)).toEqual(['accountsChanged', [team]]))
    p.stop()
  })

  it('a request to connect waiting from the same site gets the account the bar connected', async () => {
    const { db } = await freshDb()
    const p = await panelWithPage(db, SITE)
    ;(globalThis as any).location.hash = '#/dapp'
    const asked = enqueue({ origin: SITE, tabId: 7 }, null, { kind: 'connect' })
    await grantSite(db, SITE, SEPOLIA, wallet)
    expect(await asked).toEqual([getAddress(wallet)])
    expect(asks()).toEqual([])
    p.stop()
  })

  it('Disconnect revokes it: the page hears accountsChanged([]) and gets no account; another site stays; the bar and Connected sites hear of it', async () => {
    const { db } = await freshDb()
    const heard = vi.fn()
    const stopWatch = watchSites(heard)
    const p = await panelWithPage(db, SITE)
    await connectFromBar(db, owner, SITE, SEPOLIA, wallet)
    await grantSite(db, 'https://another.example', SEPOLIA, wallet)
    await vi.waitFor(() => expect(p.events.at(-1)).toEqual(['accountsChanged', [getAddress(wallet)]]))
    await disconnect(db, SITE)
    await vi.waitFor(() => expect(p.events.at(-1)).toEqual(['accountsChanged', []]))
    expect(await p.provider.request({ method: 'eth_accounts' })).toEqual([])
    expect((await sites(db)).map((s) => s.origin)).toEqual(['https://another.example'])
    expect(heard).toHaveBeenCalledTimes(3)
    stopWatch()
    p.stop()
  })

  it('a site’s own request and Connected sites go through the same grant', async () => {
    const { db } = await freshDb()
    ;(globalThis as any).location = { hash: '#/' }
    const asked = enqueue({ origin: SITE, tabId: 5 }, null, { kind: 'connect' })
    await connectSite(db, asks()[0], wallet)
    expect(await asked).toEqual([getAddress(wallet)])
    const team = randAddress()
    await addSafe(db, SEPOLIA, team)
    await renameSafe(db, SEPOLIA, team, 'Treasury')
    await moveSite(db, SITE, SEPOLIA, team)
    expect((await sites(db)).map((s) => s.safe)).toEqual([getAddress(team)])
  })
})

describe('in the design system (design/components.css, 48)', () => {
  it('the subdomains cut at their start: right to left, their overflow an ellipsis, on one line; the registrable domain never cut, wrapping where it alone is too long', () => {
    const sub = rule('.site-bar__sub')
    for (const d of ['min-width: 0;', 'overflow: hidden;', 'direction: rtl;', 'text-overflow: ellipsis;', 'white-space: nowrap;']) expect(sub).toContain(d)
    const domain = rule('.site-bar__domain')
    for (const d of ['flex: 0 0 auto;', 'max-width: 100%;', 'overflow-wrap: anywhere;']) expect(domain).toContain(d)
  })

  it('on top only: ruled above and below, not sticky; the foot variant gone; the panel a layer over the screen under the bar', () => {
    expect(rule('.site-bar')).toContain('border-block: var(--rule-w) solid var(--rule);')
    expect(rule('.site-bar')).not.toContain('sticky')
    expect(css).not.toContain('.site-bar--foot')
    for (const d of ['position: absolute;', 'top: 100%;']) expect(rule('.site-bar__panel')).toContain(d)
  })

  it('the connected mark in dusk, a token of its own; the icon 16 px; the row and its buttons whole 44 px targets', () => {
    expect(rule('.site-bar__mark')).toContain('background: var(--site-connected);')
    expect(tokens).toMatch(/--site-connected: var\(--stratum-dusk\);/)
    expect(tokens).toMatch(/--site-icon: var\(--picture-sm\);/)
    expect(rule('.site-bar__row')).toContain('min-height: var(--target);')
    expect(rule('.menu-button')).toContain('min-height: var(--target);')
    expect(rule('.site-icon--grey > img')).toContain('filter: grayscale(1);')
    expect(rule('.site-icon--tint > img')).toContain('filter: url("#site-icon-duotone");')
  })

  it('the icon for Disconnect is in the sprite', () => {
    expect(readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')).toContain('<symbol id="site-disconnect" viewBox="0 0 24 24">')
  })
})

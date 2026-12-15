// The site bar (screens/site-bar.tsx, #181), one row since 15 Dec, its third round the same day: what
// it says of the site in the active tab (the host as the browser gives it, on two lines at most, its
// first labels cut past them and its registrable domain never, whole in a tip where it is cut; the
// favicon tinted, or a letter disc), connected (the mark, Details, Disconnect, the exit) or not (a small
// Connect); Details (the account the site sees, a tap on it opening the choice of another); the
// connect steps (the wallet, the network with its logo, skipped for an account on one network, what
// the site gets); the screens it stands on; a site's own request to connect in the same steps, with
// Cancel (#261). And the trust it carries: the origin comes from the browser only, Connect grants
// exactly that origin and tells its page, Disconnect revokes it, and the bar never shows a name the
// page gives. Its look in the design system's copy (design/components.css,
// 48).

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
import { type BarActions, type BarSite, type Flow, type HostFit, type Open, type Step, type StepActions, FlowPanel, SiteBarView, TEXTS, accountOnScreen, askIcon, barAccount, barChoices, barSite, chainFor, connectFromBar, firstFlow, hostOf, siteBarShown, stepAfter, stepBefore } from '../src/screens/site-bar'
import { connectNetworks, networkLogo, STAND_IN_NETWORKS } from '../src/lib/site-chains'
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
    expect(barAccount(site(wallet), owner, undefined)).toEqual({
      chain: SEPOLIA,
      safe: getAddress(wallet),
      name: 'Winterlock Wallet',
      network: 'Sepolia',
      mark: 'sepolia',
      own: true,
    })
    expect(barAccount(site(team), owner, 'Treasury')).toMatchObject({ name: 'Safe: Treasury', own: false })
    expect(barAccount(site(team), owner, undefined).name).toBe('Safe')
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
  const connected = (s: Partial<ReturnType<typeof barAccount>> = {}, origin = SITE): BarSite => barSite(origin, { ...barAccount(site(wallet, origin), owner, undefined), ...s }, LIST)
  const view = (s: BarSite, o: { open?: Open; flow?: Flow | null; icon?: string | null; on?: Partial<BarActions>; fit?: HostFit } = {}) =>
    expand(SiteBarView({ site: s, icon: o.icon === undefined ? 'data:image/png;base64,AAAA' : o.icon, open: o.open ?? null, flow: o.flow ?? null, owner, on: { ...noop, ...o.on }, fit: o.fit })) as Node

  it('connected, one row in two groups: the site (its icon, its host in its two parts, the mark), then Details and Disconnect; nothing open', () => {
    const tree = view(connected())
    expect(tree.type).toBe('section')
    expect(tree.props.class).toBe('site-bar stratum--night stratum--grain')
    expect([tree.props['aria-label'], tree.props['data-origin'], tree.props['data-connected']]).toEqual([TEXTS.region, SITE, 'yes'])
    const [row] = find(tree, 'site-bar__row')
    expect(shown(row)).toBe('app.uniswap.org')
    expect(text(row)).toBe('app.uniswap.org, connected')
    expect(kids(row).map((k) => (k as Node).props.class)).toEqual(['site-bar__site', 'site-bar__tools'])
    const [group] = find(row, 'site-bar__site')
    expect(kids(group).map((k) => (k as Node).props.class)).toEqual(['site-icon', 'site-bar__host', 'site-bar__mark', 'sr-only'])
    // whole, the host is words and no control, with no tip
    const [host] = byTestid(tree, 'site-bar-host')
    expect([host.type, host.props.title, text(host)]).toEqual(['span', undefined, 'app.uniswap.org'])
    expect(find(tree, 'term')).toHaveLength(0)
    // a break allowed after each dot, and between the subdomains and the registrable domain
    expect(byType(host, 'wbr')).toHaveLength(2)
    expect(text(find(host, 'site-bar__sub')[0])).toBe('app.')
    const [domain] = find(host, 'site-bar__domain')
    expect([domain.props.class, text(domain)]).toEqual(['site-bar__domain site-bar__domain--line', 'uniswap.org'])
    expect(byTestid(tree, 'site-bar-mark')).toHaveLength(1)
    const [more] = byTestid(tree, 'site-bar-expand')
    expect([more.type, more.props.class, more.props['aria-expanded'], more.props['aria-label'], more.props.title]).toEqual(['button', 'menu-button site-bar__expand', 'false', 'Details of app.uniswap.org', 'Details'])
    const [off] = byTestid(tree, 'site-bar-disconnect')
    expect([off.type, off.props.class, off.props['aria-label'], off.props.title]).toEqual(['button', 'menu-button site-bar__disconnect', 'Disconnect app.uniswap.org', 'Disconnect'])
    expect(byType(off, 'use')[0].props.href).toMatch(/#site-disconnect$/)
    expect(byTestid(tree, 'site-bar-connect')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-panel')).toHaveLength(0)
  })

  it('Disconnect, the exit: the sprite’s site-disconnect, an arrow leaving a box; the other drawings gone (Q111)', () => {
    const [off] = byTestid(view(connected()), 'site-bar-disconnect')
    expect(byType(off, 'use').map((u) => u.props.href.split('#')[1])).toEqual(['site-disconnect'])
    expect(off.props['data-look']).toBeUndefined()
    const sprite = readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')
    expect(sprite).toContain('<symbol id="site-disconnect" viewBox="0 0 24 24">\n    <path d="M11 4H4v16h7M9 12h11M16 8l4 4-4 4"')
    for (const gone of ['site-disconnect-exit', 'site-disconnect-power', 'site-disconnect-plug']) expect(sprite).not.toContain(`id="${gone}"`)
  })

  it('a long host on two lines at most: its first labels cut, "…" in their place, the registrable domain never; cut, a term whose tip and words for a screen reader are the whole host', () => {
    const plain = view(connected({}, 'https://uniswap.org'))
    expect(find(plain, 'site-bar__sub')).toHaveLength(0)
    const origin = 'https://connect.wallet.app.example.org.claim-rewards.example'
    const whole = view(connected({}, origin))
    expect(text(find(whole, 'site-bar__sub')[0])).toBe('connect.wallet.app.example.org.')
    expect(text(find(whole, 'site-bar__domain')[0])).toBe('claim-rewards.example')
    // cut by the first two labels, the registrable domain on one line
    const cut = view(connected({}, origin), { fit: { cut: 'connect.'.length, line: true } })
    const [host] = byTestid(cut, 'site-bar-host')
    expect([host.type, host.props.class, host.props['data-cut']]).toEqual(['button', 'term__label site-bar__host', '8'])
    expect(shown(host)).toBe('…wallet.app.example.org.claim-rewards.example')
    expect(text(find(host, 'site-bar__sub')[0])).toBe('…wallet.app.example.org.')
    expect(find(host, 'site-bar__domain')[0].props.class).toBe('site-bar__domain site-bar__domain--line')
    // a screen reader hears the whole host, never the cut one
    expect(find(host, 'sr-only').map(text)).toEqual(['connect.wallet.app.example.org.claim-rewards.example'])
    expect(kids(host)[0]).toMatchObject({ type: 'span', props: { 'aria-hidden': 'true' } })
    const [term] = find(cut, 'term')
    expect(term.props.class).toBe('term site-bar__term')
    const [tip] = byTestid(term, 'site-bar-full')
    expect([tip.props.class, tip.props['aria-hidden'], text(tip)]).toEqual(['term__tip site-bar__full', 'true', 'connect.wallet.app.example.org.claim-rewards.example'])
    // the registrable domain longer than a line: it may break, and never loses a character
    const long = view(connected({}, origin), { fit: { cut: 'connect.wallet.app.'.length, line: false } })
    expect(find(long, 'site-bar__domain')[0].props.class).toBe('site-bar__domain')
    expect(shown(byTestid(long, 'site-bar-host')[0])).toBe('…example.org.claim-rewards.example')
  })

  it('Details, one tap: the account the site sees, its picture with the badge, its name and the network; a tap on it chooses another account, with no Switch account', () => {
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
    expect([account.type, account.props.type, account.props.class]).toEqual(['button', 'button', 'site-bar__account'])
    expect(shown(account)).toBe('Winterlock Wallet·Sepolia')
    expect(text(account)).toBe('Sees Winterlock Wallet· on Sepolia, signs with hash-based keys. Choose another account')
    expect(byTestid(account, 'addr-pic').map((p) => p.props['data-size'])).toEqual([24])
    expect(byTestid(account, 'addr-cue')).toHaveLength(1)
    expect(byTestid(account, 'net-mark').map((m) => [m.props['data-mark'], m.props.title])).toEqual([['sepolia', 'Sepolia']])
    // the chevron right after the network's name, in the same piece
    const [network] = byTestid(account, 'site-bar-network')
    expect(find(network, 'site-bar__chevron')).toHaveLength(1)
    expect((kids(network).at(-1) as Node).props.class).toBe('site-bar__chevron')
    account.props.onClick()
    expect(switchAccount).toHaveBeenCalledTimes(1)
    expect(text(panel)).not.toContain('Switch account')
    expect(byTestid(panel, 'site-bar-switch')).toHaveLength(0)
    expect(byType(panel, 'a')).toHaveLength(0)
  })

  it('Details of a team Safe’s site: no badge, the same button; on a mainnet, the network’s logo', () => {
    const team = getAddress(randAddress())
    const tree = view(connected({ safe: team, name: 'Safe: Treasury', own: false }), { open: 'details' })
    const [account] = byTestid(tree, 'site-bar-account')
    expect(account.type).toBe('button')
    expect(byTestid(account, 'addr-cue')).toHaveLength(0)
    expect(text(account)).toBe('Sees Safe: Treasury· on Sepolia. Choose another account')
    const op = view(connected({ chain: 10, network: 'OP Mainnet', mark: 'op' }), { open: 'details' })
    const [logo] = byTestid(op, 'net-logo')
    expect([logo.type, logo.props.class, logo.props.src, logo.props.alt, logo.props.title, logo.props.width]).toEqual(['img', 'net-logo', networkLogo(10), '', 'OP Mainnet', 16])
    expect(byTestid(op, 'net-mark')).toHaveLength(0)
  })

  it('Disconnect, one tap', () => {
    const off = vi.fn()
    byTestid(view(connected(), { on: { disconnect: off } }), 'site-bar-disconnect')[0].props.onClick()
    expect(off).toHaveBeenCalledTimes(1)
  })

  it('a site that isn’t connected: its icon and host, no mark, and a small Connect in the actions’ place; Cancel while the steps are open', () => {
    const connect = vi.fn()
    const tree = view(barSite(SITE, null, LIST), { on: { connect } })
    expect(tree.props['data-connected']).toBe('no')
    expect(text(find(tree, 'site-bar__row')[0])).toBe('app.uniswap.orgConnect')
    expect(byTestid(tree, 'site-bar-mark')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-disconnect')).toHaveLength(0)
    expect(byTestid(tree, 'site-bar-expand')).toHaveLength(0)
    const [c] = byTestid(tree, 'site-bar-connect')
    // a quiet chip, no button of the system's sizes
    expect([c.props.class, c.props['aria-expanded'], c.props['aria-label'], text(c)]).toEqual(['site-bar__connect', 'false', 'Connect app.uniswap.org', 'Connect'])
    c.props.onClick()
    expect(connect).toHaveBeenCalledTimes(1)
    const open = view(barSite(SITE, null, LIST), { open: 'wallet', flow: { choices: null, pick: null, chain: null, busy: false, error: null } })
    const [cancel] = byTestid(open, 'site-bar-connect')
    expect([cancel.props['aria-expanded'], cancel.props['aria-label'], text(cancel)]).toEqual(['true', 'Cancel connecting app.uniswap.org', 'Cancel'])
    expect(text(byTestid(open, 'site-bar-panel')[0])).toBe(TEXTS.reading)
  })

  it('the icon: the favicon tinted in the duotone, its filter in the bar (Q110); a letter disc where there is no favicon or it doesn’t load', () => {
    const tree = view(connected())
    const [i] = byTestid(tree, 'site-icon')
    expect([i.props.class, i.props['aria-hidden'], byType(i, 'img')[0].props.src, byType(i, 'img')[0].props.alt]).toEqual(['site-icon', 'true', 'data:image/png;base64,AAAA', ''])
    expect(byType(tree, 'filter').map((f) => f.props.id)).toEqual(['site-icon-duotone'])
    const none = view(connected(), { icon: null })
    const [l] = byTestid(none, 'site-icon')
    // the registrable domain's first letter, never a name the page gives; no filter to carry
    expect([l.props.class, text(l), byType(l, 'img')]).toEqual(['site-icon site-icon--letter', 'U', []])
    expect(byType(none, 'filter')).toEqual([])
    // an icon that doesn't load gives way to the letter
    const iconFailed = vi.fn()
    byType(view(connected(), { on: { iconFailed } }), 'img')[0].props.onError()
    expect(iconFailed).toHaveBeenCalledTimes(1)
  })
})

describe('connecting from the bar: the wallet, the network, what the site gets', () => {
  afterEach(() => {
    STAND_IN_NETWORKS.length = 0
  })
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
    expand(SiteBarView({ site: barSite(SITE, null, LIST), icon: null, open, flow: f, owner, on: { ...noop, ...on } })) as Node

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

  it('the networks offered: the build’s, or the play page’s stand-in in place of them; Base not until the wallet serves it (Q112)', () => {
    // this build has Sepolia alone, a test network
    expect(connectNetworks()).toEqual([SEPOLIA])
    STAND_IN_NETWORKS.push(1, 10, 42161)
    expect(connectNetworks()).toEqual([1, 10, 42161])
    expect(barChoices([], owner, connectNetworks())[0].chains).toEqual([1, 10, 42161])
    // each mainnet by its logo, from the design copy; a test network has none
    for (const c of [1, 10, 42161]) expect(networkLogo(c), String(c)).toMatch(new RegExp(`network-logos/${c}\\.svg`))
    expect(networkLogo(SEPOLIA)).toBeNull()
  })

  it('the steps: the network only for an account on more than one, so a Safe on one network goes from the wallet to what the site gets, and back (Q92)', () => {
    const one = choices[1]
    const four = { ...choices[0], chains: [1, 10, 42161] }
    expect([stepAfter('wallet', four), stepAfter('network', four), stepBefore('gets', four), stepBefore('network', four)]).toEqual(['network', 'gets', 'network', 'wallet'])
    expect([stepAfter('wallet', one), stepBefore('gets', one)]).toEqual(['gets', 'wallet'])
    expect(stepAfter('wallet', undefined)).toBe('gets')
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

  it('2, the network: a radio for each of the picked account’s networks with its logo and name, and no Base (Q112); Next and Back', () => {
    const back = vi.fn()
    const pickChain = vi.fn()
    const tree = step('network', flow({ choices: [{ ...choices[0], chains: [1, 10, 42161] }], chain: 1 }), { back, pickChain })
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('Choose a network')
    expect(byType(tree, 'fieldset')[0].props['aria-labelledby']).toBe('site-bar-title')
    const radios = byTestid(tree, 'site-bar-chain')
    expect(radios.map((r) => [r.props.type, r.props['data-value'], !!r.props.checked, !!r.props.disabled])).toEqual([
      ['radio', '1', true, false],
      ['radio', '10', false, false],
      ['radio', '42161', false, false],
    ])
    const rows = find(tree, 'choice--network')
    expect(rows.map((r) => shown(r))).toEqual(['Ethereum', 'OP Mainnet', 'Arbitrum One'])
    expect(rows.map((r) => byTestid(r, 'net-logo').map((l) => [l.props.src, l.props.width]))).toEqual([1, 10, 42161].map((c) => [[networkLogo(c), 24]]))
    expect(text(tree)).not.toContain('Base')
    expect(find(tree, 'site-bar__soon')).toEqual([])
    radios[1].props.onChange()
    expect(pickChain).toHaveBeenCalledWith(10)
    byTestid(tree, 'site-bar-back')[0].props.onClick()
    expect(back).toHaveBeenCalledTimes(1)
    // a test network has no logo: its mark
    const test = step('network', flow({ choices: [{ ...choices[0], chains: [SEPOLIA, 421614] }] }))
    expect(byTestid(test, 'net-mark').map((m) => m.props['data-mark'])).toEqual(['sepolia', 'arbitrum'])
    expect(byTestid(test, 'net-logo')).toHaveLength(0)
  })

  it('3, what the site gets: the account and network as the account’s line shows them, Max’s words, Connect and Back; busy, the buttons wait; an error shows', () => {
    const grant = vi.fn()
    const tree = step('gets', flow({ pick: team }), { grant })
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('What the site gets')
    // the network shows here where its step was skipped; the line is words, no button
    expect(shown(byTestid(tree, 'site-bar-account')[0])).toBe('Safe: Treasury·Sepolia')
    expect(byTestid(tree, 'site-bar-account')[0].type).toBe('p')
    expect(byTestid(tree, 'site-bar-network')[0].props['data-chain']).toBe(String(SEPOLIA))
    const eth = step('gets', flow({ choices: [{ ...choices[0], chains: [1, 10, 42161] }], chain: 1 }))
    expect(shown(byTestid(eth, 'site-bar-account')[0])).toBe('Winterlock Wallet·Ethereum')
    expect(byTestid(eth, 'net-logo')[0].props.src).toBe(networkLogo(1))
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

describe('a site’s own request to connect, in the bar’s steps and words (#261)', () => {
  afterEach(() => {
    STAND_IN_NETWORKS.length = 0
  })
  const team = getAddress(randAddress())
  const choices = barChoices(
    [
      { chain: SEPOLIA, safe: team, at: 1, name: 'Treasury' },
      { chain: SEPOLIA, safe: wallet, at: 2, solo: true },
    ],
    owner,
    [SEPOLIA, 421614],
  )
  const flow = (o: Partial<Flow> = {}): Flow => ({ choices, pick: wallet, chain: SEPOLIA, busy: false, error: null, ...o })
  const steps = (s: Step, f: Flow, on: Partial<StepActions> = {}, asked: number | null = null) =>
    expand(FlowPanel({ step: s, flow: f, owner, on: { pick() {}, pickChain() {}, next() {}, back() {}, grant() {}, cancel() {}, ...on }, asked })) as Node
  const buttons = (n: Node) => byType(n, 'button').map((b) => [b.props['data-testid'], text(b), b.props.class])

  it('the network skipped where the site asked for one the account is on, shown where it isn’t, even for an account on one network', () => {
    const [own, one] = choices
    expect(own.chains).toEqual([SEPOLIA, 421614])
    expect([stepAfter('wallet', own, 421614), stepBefore('gets', own, 421614)]).toEqual(['gets', 'wallet'])
    expect([stepAfter('wallet', one, 421614), stepAfter('network', one, 421614), stepBefore('gets', one, 421614)]).toEqual(['network', 'gets', 'network'])
    // asking for none, as eth_requestAccounts does: the bar's rule
    expect([stepAfter('wallet', own, null), stepAfter('wallet', one, null)]).toEqual(['network', 'gets'])
  })

  it('Cancel on each step after its buttons, the request’s Reject, which works at once; none in the bar', () => {
    const cancel = vi.fn()
    expect(buttons(steps('wallet', flow(), { cancel }))).toEqual([
      ['site-bar-next', 'Next', 'btn btn--primary'],
      ['dapp-reject', 'Cancel', 'btn btn--secondary'],
    ])
    expect(buttons(steps('network', flow(), { cancel })).map((b) => b[0])).toEqual(['site-bar-next', 'site-bar-back', 'dapp-reject'])
    const gets = steps('gets', flow(), { cancel })
    expect(buttons(gets).map((b) => b[0])).toEqual(['site-bar-grant', 'site-bar-back', 'dapp-reject'])
    expect(text(byTestid(gets, 'site-bar-gets')[0])).toBe('Sees this account’s address and balances. Asks you before anything is signed or sent.')
    byTestid(gets, 'dapp-reject')[0].props.onClick()
    expect(cancel).toHaveBeenCalledTimes(1)
    // while the accounts are read, Cancel alone; busy connecting, it waits too
    expect(buttons(steps('wallet', flow({ choices: null }), { cancel })).map((b) => b[0])).toEqual(['dapp-reject'])
    expect(byTestid(steps('gets', flow({ busy: true }), { cancel }), 'dapp-reject')[0].props.disabled).toBe(true)
    // the bar's own steps: Cancel is its chip, never a button here
    const bar = expand(SiteBarView({ site: barSite(SITE, null, LIST), icon: null, open: 'gets', flow: flow(), owner, on: noop })) as Node
    expect(byTestid(bar, 'dapp-reject')).toHaveLength(0)
  })

  it('a network the account isn’t on: its networks to choose from, with a word on what the site asked for; none where it is on it', () => {
    const tree = steps('network', flow({ pick: team }), {}, 421614)
    expect(text(byTestid(tree, 'site-bar-title')[0])).toBe('Choose a network')
    const [word] = byTestid(tree, 'site-bar-asked')
    expect([text(word), word.props.class, word.props['data-chain']]).toEqual(['The site asked for Arbitrum Sepolia. This account isn’t on it.', 'site-bar__gets', '421614'])
    expect(byTestid(tree, 'site-bar-chain').map((r) => r.props['data-value'])).toEqual([String(SEPOLIA)])
    expect(byTestid(steps('network', flow(), {}, 421614), 'site-bar-asked')).toHaveLength(0)
    expect(byTestid(steps('network', flow({ pick: team })), 'site-bar-asked')).toHaveLength(0)
  })

  it('the account first picked: the one named where the member has it on that network; asked for a network, one on it, on it', async () => {
    const { db } = await freshDb()
    await addSafe(db, SEPOLIA, team)
    STAND_IN_NETWORKS.push(SEPOLIA, 421614)
    const pick = async (from: { chain: number; safe: Address } | null, asked?: number) => {
      const f = await firstFlow(db, owner, from, asked)
      return [f.choices!.map((c) => c.safe), f.pick, f.chain]
    }
    expect(await pick({ chain: SEPOLIA, safe: team })).toEqual([[wallet, team], team, SEPOLIA])
    expect(await pick(null)).toEqual([[wallet, team], wallet, SEPOLIA])
    expect(await pick({ chain: SEPOLIA, safe: team }, 421614)).toEqual([[wallet, team], wallet, 421614])
    expect(await pick({ chain: SEPOLIA, safe: wallet }, SEPOLIA)).toEqual([[wallet, team], wallet, SEPOLIA])
  })

  it('the icon from the browser for the site asking: the active tab’s where it shows that site, else Chrome’s favicon cache for its origin', async () => {
    const { db } = await freshDb()
    const p = await panelWithPage(db, SITE)
    expect(askIcon(SITE)).toBeNull()
    ;(globalThis as any).chrome.runtime.getManifest = () => ({ permissions: ['favicon'] })
    ;(globalThis as any).chrome.runtime.getURL = (path: string) => `chrome-extension://abc${path}`
    const cache = (o: string) => `chrome-extension://abc/_favicon/?${new URLSearchParams({ pageUrl: o, size: '32' })}`
    expect([askIcon(SITE), askIcon('https://other.example')]).toEqual([cache(SITE), cache('https://other.example')])
    p.stop()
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
    const tree = expand(SiteBarView({ site: barSite(activeSite()!, null, LIST), icon: null, open: null, flow: null, owner, on: noop }))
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

  it('Another account, chosen from Details: the site sees it from then on, and its page hears it', async () => {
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

  it('a site’s own request, in the bar’s steps: the origin the browser gave for the page that asked, whatever it says, granted exactly, on the network chosen; one asked for another network refused (#261)', async () => {
    const { db } = await freshDb()
    const p = await panelWithPage(db, SITE, { origin: 'https://evil.example' })
    ;(globalThis as any).location.hash = '#/dapp'
    const asking = p.provider.request({ method: 'eth_requestAccounts', params: [{ origin: 'https://evil.example' }] })
    await vi.waitFor(() => expect(asks()).toHaveLength(1))
    expect(asks()[0]).toMatchObject({ origin: SITE, tabId: 7, want: { kind: 'connect' } })
    await connectSite(db, asks()[0], wallet, SEPOLIA)
    expect(await asking).toEqual([getAddress(wallet)])
    expect(await sites(db)).toEqual([{ origin: SITE, chain: SEPOLIA, safe: getAddress(wallet), at: expect.any(Number) }])
    await vi.waitFor(() => expect(p.events).toContainEqual(['accountsChanged', [getAddress(wallet)]]))
    // a request for a network the member didn't choose: refused as the member's no, the site on the one chosen
    const other = enqueue({ origin: SITE, tabId: 7 }, null, { kind: 'connect', chain: 421614 }).catch(rpcError)
    const none = enqueue({ origin: SITE, tabId: 7 }, null, { kind: 'connect' })
    await connectSite(db, asks()[0], wallet, SEPOLIA)
    expect(await other).toEqual({ code: 4001, message: 'The user rejected the request.' })
    expect(await none).toEqual([getAddress(wallet)])
    expect(asks()).toEqual([])
    expect((await sites(db)).map((s) => [s.origin, s.chain])).toEqual([[SITE, SEPOLIA]])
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
  it('the host: wrapping between its labels, the registrable domain on one line where one holds it; cut, a term’s label whose tip wraps the whole host', () => {
    const host = rule('.site-bar__host')
    for (const d of ['display: block;', 'min-width: 0;', 'overflow-wrap: anywhere;', 'font-weight: var(--weight-semibold);', 'line-height: var(--leading-tight);']) expect(host).toContain(d)
    expect(rule('.site-bar__domain--line')).toContain('white-space: nowrap;')
    expect(rule('.site-bar__term')).toContain('min-width: 0;')
    expect(rule('.site-bar__full')).toContain('overflow-wrap: anywhere;')
    // the CSS cuts nothing now: the app measures the host and cuts whole labels
    expect(css).not.toMatch(/\.site-bar__sub \{[^}]*direction: rtl/)
    for (const sel of ['.term', '.term__label', '.term__tip']) rule(sel)
    // a term's label underlined dotted, the cut host not (Q110): its "…" says it is cut
    expect(rule('.term__label')).toContain('text-decoration: underline dotted;')
    expect(rule('.site-bar__term > .site-bar__host')).toContain('text-decoration: none;')
  })

  it('spacing: the site and its actions two groups 12 px apart, the items in each 8 px apart, the chevron 4 px from the network’s name', () => {
    expect(rule('.site-bar__row')).toContain('gap: var(--space-3);')
    expect(rule('.site-bar__site')).toContain('gap: var(--space-2);')
    expect(rule('.site-bar__tools')).toContain('gap: var(--space-2);')
    expect(rule('.site-bar__network')).toContain('gap: var(--space-1);')
    expect(rule('.site-bar__network')).toContain('white-space: nowrap;')
    expect(rule('.site-bar__tools > .menu-button:last-child')).toContain('margin-inline-end')
  })

  it('Connect a quiet chip: the small size inside the field’s edge, the state chip’s padding, no fill; its target 44 px', () => {
    const c = rule('.site-bar__connect')
    for (const d of ['padding: var(--space-1) var(--space-2);', 'border: var(--rule-w) solid var(--field-edge);', 'border-radius: var(--radius);', 'background: none;', 'font-size: var(--text-small);']) expect(c).toContain(d)
    expect(c).not.toContain('--state-amber')
    expect(rule('.site-bar__connect::before')).toContain('height: max(100%, var(--target));')
  })

  it('a network’s logo round, 16 px in a line and 24 px in the choice; the choice one 44 px line; no network shown that can’t be chosen', () => {
    expect(rule('.net-logo')).toContain('border-radius: var(--radius-round);')
    expect(rule('.net-logo')).toContain('width: var(--net-mark);')
    expect(rule('.choice--network .net-logo')).toContain('width: var(--picture);')
    expect(rule('.choice--network')).toContain('align-items: center;')
    expect(css).not.toContain('.choice--network:has(> input:disabled)')
    expect(css).not.toContain('.site-bar__soon')
    expect(rule('button.site-bar__account')).toContain('cursor: pointer;')
  })

  it('on top only: ruled below, the screen bar’s rule above it, not sticky; the foot variant gone; the panel a layer over the screen under the bar', () => {
    expect(rule('.site-bar')).toContain('border-bottom: var(--rule-w) solid var(--rule);')
    expect(rule('.site-bar')).not.toContain('border-block')
    expect(rule('.site-bar')).not.toContain('sticky')
    expect(css).not.toContain('.site-bar--foot')
    for (const d of ['position: absolute;', 'top: 100%;']) expect(rule('.site-bar__panel')).toContain(d)
  })

  it('the connected mark in dusk, a token of its own; the icon 16 px, the favicon tinted, no other look', () => {
    expect(rule('.site-bar__mark')).toContain('background: var(--site-connected);')
    expect(tokens).toMatch(/--site-connected: var\(--stratum-dusk\);/)
    expect(tokens).toMatch(/--site-icon: var\(--picture-sm\);/)
    expect(rule('.site-icon > img')).toContain('filter: url("#site-icon-duotone");')
    for (const gone of ['.site-icon--colour', '.site-icon--grey', '.site-icon--tint']) expect(css).not.toContain(gone)
  })

  it('the bar 44 px tall connected or not (Q111): Details and Disconnect 36 px boxes whose targets reach 44, as Connect’s, so the row’s padding and its tallest item make 44 either way', () => {
    const px = (name: string) => {
      const v = new RegExp(`--${name}: ([\\d.]+)(px|rem);`).exec(tokens)!
      return Number(v[1]) * (v[2] === 'rem' ? 16 : 1)
    }
    const num = (name: string) => Number(new RegExp(`--${name}: ([\\d.]+);`).exec(tokens)![1])
    const row = rule('.site-bar__row')
    expect(row).toContain('min-height: var(--target);')
    expect(row).toContain('padding: var(--space-1) var(--screen-side);')
    const tools = rule('.site-bar__tools > .menu-button')
    for (const d of ['position: relative;', 'min-width: var(--space-8);', 'min-height: var(--space-8);']) expect(tools).toContain(d)
    for (const d of ['width: var(--target);', 'height: var(--target);']) expect(rule('.site-bar__tools > .menu-button::before')).toContain(d)
    expect(rule('.site-bar__tools > .menu-button:last-child')).toContain('margin-inline-end: calc((var(--space-5) - var(--space-8)) / 2);')
    // the host's two lines, the buttons' box, Connect's chip: none taller than the row less its padding
    const room = px('target') - 2 * px('space-1')
    const host = 2 * px('text-ui') * num('leading-tight')
    const chip = px('text-small') * num('leading-tight') + 2 * px('space-1') + 2 * px('rule-w')
    expect([host, px('space-8'), chip].every((h) => h <= room + 0.01)).toBe(true)
    expect(px('space-8')).toBe(room)
    // the row with the menu's 44 px buttons was 52
    expect(px('target') + 2 * px('space-1')).toBe(52)
  })
})

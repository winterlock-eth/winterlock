// The site bar (screens/site-bar.tsx, #181): what it says of a connected site (the host cut at its
// start by its CSS, the account as the switcher names it, the network's mark and name), its line a
// link where the site's account isn't the one on screen (Q36), Disconnect on the bar (Q34), the
// screens it stands on, and its two positions, under the screen bar or at the foot (Q33). Its words
// and positions in the design system's copy (design/components.css, 48).

import { readFileSync } from 'node:fs'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { addSafe } from '../src/lib/admin-join'
import { renameSafe } from '../src/lib/account-menu'
import { type Site, connectSite, disconnect, enqueue, asks, moveSite, sites, watchSites } from '../src/lib/dapp-ext'
import { soloSafe } from '../src/lib/solo'
import { type BarSite, SiteBarView, TEXTS, accountOnScreen, barSite, hostOf, siteBarShown } from '../src/screens/site-bar'
import { siteBarAt } from '../src/ui'
import { freshDb, randAddress } from './helpers'

const SEPOLIA = 11155111
const SITE = 'https://app.uniswap.org'
const owner = randAddress()
const wallet = soloSafe(owner)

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
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, c: string): Node[] => [...(isNode(n) && String(n.props.class ?? '').split(' ').includes(c) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, c))]
const byTestid = (n: unknown, t: string): Node[] => [...(isNode(n) && n.props['data-testid'] === t ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => byTestid(x, t))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
/** What shows: the text without the words for a screen reader alone. */
const shown = (n: unknown): string => (isNode(n) && String(n.props.class ?? '').split(' ').includes('sr-only') ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(shown).join('') : kids(n).map(shown).join(''))

/** A CSS rule of the design system's copy (design/components.css), its declarations. */
const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

const site = (safe: string, origin = SITE, chain = SEPOLIA): Site => ({ origin, chain, safe: getAddress(safe), at: 1 })

describe('what the bar says of a connected site', () => {
  it('the host alone: no scheme, no path, the port where there is one', () => {
    expect(hostOf('https://app.uniswap.org')).toBe('app.uniswap.org')
    expect(hostOf('http://localhost:5173')).toBe('localhost:5173')
    // a host in other scripts as the browser gives it, in punycode: a Cyrillic "а" for a Latin one shows
    expect(hostOf('https://xn--pple-43d.com')).toBe('xn--pple-43d.com')
    expect(hostOf('not an origin')).toBe('not an origin')
  })

  it('the account as the switcher names it, the network by its mark and name; the member’s own wallet takes the badge', () => {
    const team = randAddress()
    expect(barSite(site(wallet), owner, undefined, { chain: SEPOLIA, safe: wallet })).toEqual({
      origin: SITE,
      host: 'app.uniswap.org',
      chain: SEPOLIA,
      safe: getAddress(wallet),
      name: 'Winterlock Wallet',
      network: 'Sepolia',
      mark: 'sepolia',
      own: true,
      other: false,
    })
    expect(barSite(site(team), owner, 'Treasury', null)).toMatchObject({ name: 'Safe: Treasury', own: false })
    expect(barSite(site(team), owner, undefined, null).name).toBe('Safe')
  })

  it('another account than the one on screen: the line opens that account (Q36); the same in other letters is the same', () => {
    const team = randAddress()
    expect(barSite(site(team), owner, undefined, { chain: SEPOLIA, safe: wallet }).other).toBe(true)
    expect(barSite(site(team), owner, undefined, { chain: SEPOLIA, safe: getAddress(team.toLowerCase()) }).other).toBe(false)
    // the same address on another network is another account
    expect(barSite(site(team), owner, undefined, { chain: 1, safe: team }).other).toBe(true)
    // none chosen: the site's account isn't on screen
    expect(barSite(site(team), owner, undefined, null).other).toBe(true)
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

  it('on top or at the foot as the slot says (Q33), nowhere on a screen with a foot of its own', () => {
    expect(siteBarAt({ place: 'top' }, false)).toBe('top')
    expect(siteBarAt({ place: 'foot' }, false)).toBe('foot')
    expect(siteBarAt({ place: 'top' }, true)).toBeNull()
    expect(siteBarAt({ place: 'foot' }, true)).toBeNull()
    // before setup, and on the flat routes, no slot
    expect(siteBarAt(null, false)).toBeNull()
  })
})

describe('the bar', () => {
  const view = (s: Partial<BarSite> = {}, place: 'top' | 'foot' = 'top', onDisconnect = () => {}) =>
    expand(SiteBarView({ site: { ...barSite(site(wallet), owner, undefined, { chain: SEPOLIA, safe: wallet }), ...s }, place, onDisconnect }))

  it('the site and Disconnect, then the account the site sees, in the same words in both positions', () => {
    for (const place of ['top', 'foot'] as const) {
      const tree = view({}, place) as Node
      expect(tree.type).toBe('section')
      expect(tree.props.class).toBe(`site-bar site-bar--${place} stratum--night stratum--grain`)
      expect([tree.props['aria-label'], tree.props['data-origin'], tree.props['data-place']]).toEqual([TEXTS.region, SITE, place])
      const [row, off, account] = kids(tree) as Node[]
      expect(row.props.class).toBe('site-bar__site')
      expect(shown(row)).toBe('Connected app.uniswap.org')
      // the host, cut at its start by its CSS (below), whole in its title, a left-to-right isolate
      const [host] = byTestid(tree, 'site-bar-host')
      expect([host.props.title, text(host)]).toEqual([SITE, 'app.uniswap.org'])
      expect([(kids(host)[0] as Node).type, (kids(host)[0] as Node).props.dir]).toEqual(['bdi', 'ltr'])
      expect([off.type, off.props.class, text(off), off.props['aria-label']]).toEqual(['button', 'btn btn--secondary site-bar__disconnect', 'Disconnect', 'Disconnect app.uniswap.org'])
      // the account on screen: words, not a link; its picture with the badge, its name, the network
      expect([account.type, account.props['data-other']]).toEqual(['p', 'no'])
      expect(shown(account)).toBe('Winterlock Wallet·Sepolia')
      expect(text(account)).toBe('Sees Winterlock Wallet· on Sepolia, signs with hash-based keys')
      expect(byTestid(account, 'addr-pic').map((p) => p.props['data-size'])).toEqual([24])
      expect(byTestid(account, 'addr-cue')).toHaveLength(1)
      expect(byTestid(account, 'net-mark').map((m) => [m.props['data-mark'], m.props.title])).toEqual([['sepolia', 'Sepolia']])
    }
  })

  it('a team Safe’s picture takes no badge; another account’s line is a link to its home, with a chevron', () => {
    const team = getAddress(randAddress())
    const tree = view({ safe: team, name: 'Safe: Treasury', own: false, other: true })
    const [account] = byTestid(tree, 'site-bar-account')
    expect([account.type, account.props.href, account.props['data-other']]).toEqual(['a', `#/safe/${SEPOLIA}/${team}`, 'yes'])
    expect(byTestid(account, 'addr-cue')).toHaveLength(0)
    expect(find(account, 'site-bar__chevron')).toHaveLength(1)
    expect(shown(account)).toBe('Safe: Treasury·Sepolia')
    expect(text(account)).toBe('Sees Safe: Treasury· on Sepolia. Switch to it')
  })

  it('Disconnect, one tap', () => {
    const off = vi.fn()
    const [button] = byTestid(view({}, 'foot', off), 'site-bar-disconnect')
    button.props.onClick()
    expect(off).toHaveBeenCalledTimes(1)
  })

  it('Disconnect: the site sees no account until it asks again, and the bar and Connected sites hear of it', async () => {
    const { db } = await freshDb()
    const heard = vi.fn()
    const stop = watchSites(heard)
    ;(globalThis as any).location = { hash: '#/' }
    try {
      const asked = enqueue({ origin: SITE, tabId: 5 }, null, { kind: 'connect' })
      await connectSite(db, asks()[0], wallet)
      expect(await asked).toEqual([getAddress(wallet)])
      expect(heard).toHaveBeenCalledTimes(1)
      const team = randAddress()
      await addSafe(db, SEPOLIA, team)
      await renameSafe(db, SEPOLIA, team, 'Treasury')
      await moveSite(db, SITE, SEPOLIA, team)
      expect(heard).toHaveBeenCalledTimes(2)
      await disconnect(db, SITE)
      expect(heard).toHaveBeenCalledTimes(3)
      expect(await sites(db)).toEqual([])
    } finally {
      stop()
      delete (globalThis as any).location
    }
  })
})

describe('in the design system (design/components.css, 48)', () => {
  it('the host cut at its start: right to left, its overflow an ellipsis, on one line', () => {
    const host = rule('.site-bar__host')
    for (const d of ['overflow: hidden;', 'direction: rtl;', 'text-overflow: ellipsis;', 'white-space: nowrap;']) expect(host).toContain(d)
  })

  it('on top: ruled above and below, not sticky; at the foot: sticky at the panel’s foot, ruled above, under the screen bar’s layers', () => {
    expect(rule('.site-bar--top')).toContain('border-block: var(--rule-w) solid var(--rule);')
    expect(rule('.site-bar--top')).not.toContain('sticky')
    const foot = rule('.site-bar--foot')
    for (const d of ['position: sticky;', 'bottom: 0;', 'z-index: 1;', 'border-top: var(--rule-w) solid var(--rule);']) expect(foot).toContain(d)
  })

  it('each row a whole 44 px target: Disconnect a button, the account’s line its height; the name gives way, never the network', () => {
    expect(rule('.btn')).toContain('min-height: var(--target);')
    expect(rule('.site-bar__account')).toContain('min-height: var(--target);')
    for (const d of ['min-width: 0;', 'overflow: hidden;', 'text-overflow: ellipsis;']) expect(rule('.site-bar__name')).toContain(d)
    expect(rule('.site-bar__network')).toContain('flex: none;')
  })
})

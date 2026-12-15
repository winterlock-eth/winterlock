// The installed extension's version and build (#142): the line the version line and the feedback
// form share (feedback.tsx, buildLine), from the manifest's version_name, else its version, and none
// outside the extension; on the play page, the play server's build. Shown in two quiet places, each
// a button that copies the whole line: at the foot of the screen bar's menu, the whole line; at the
// welcome's foot, its short form (buildShort). Settings has no panel for it any more. Nothing here
// renders preact: the hooks are a first render's, without its effects, so the components are called
// as functions and their trees walked.

import { readFileSync } from 'node:fs'
import { type VNode, h } from 'preact'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { buildEnv, buildLine, buildShort, feedbackDetails, versionLabel } from '../src/feedback'
import { enabledChains } from '../src/lib/chains'
import type { AdminDeviceRecord } from '../src/lib/db'
import { installPanel } from '../src/play/chrome'
import { BrowserStorage } from '../src/screens/browser-storage'
import { Welcome } from '../src/screens/onboarding'
import * as settings from '../src/screens/settings'
import { CopyButton, Menu, Screen, VersionButton, VersionLine } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => ({ env: {} }),
  useId: () => 'menu-id',
}))

const SEPOLIA = [{ name: 'Sepolia' }]
const MAINNETS = [
  { name: 'Ethereum', mainnet: true },
  { name: 'OP Mainnet', mainnet: true },
  { name: 'Arbitrum One', mainnet: true },
]
const CHROME_MAC = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36'
/** The networks this test run's build serves, as the line names them. */
const names = () => enabledChains().map((c) => c.name).join(', ')

/** The side panel's page at `hash`, with the extension's manifest `manifest`. */
function inPanel(manifest: { version: string; version_name?: string }, hash = '#/settings') {
  vi.stubGlobal('location', { protocol: 'chrome-extension:', host: 'abcdefghijklmnop', hash })
  vi.stubGlobal('chrome', { runtime: { getManifest: () => manifest } })
}

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
/** A component's tree with every function component called but the Copy button, kept as it is. */
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n) || n.type === CopyButton) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
/** A button's two labels (design/components.css, 3, .btn__labels): its words, and "Copied". */
const labels = (button: Node) => Object.fromEntries(find(button, (n) => 'data-s' in n.props).map((n) => [n.props['data-s'], text(n)]))

/** The design system's copy (design/) and the app's own CSS (src/styles.css). */
const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')
const appCss = read('../src/styles.css')
const tokens = read('../../design/tokens.css')
/** A CSS rule of `sheet`, its declarations. */
const ruleIn = (sheet: string, selector: string) => {
  const at = sheet.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return sheet.slice(at, sheet.indexOf('}', at))
}
/** A length token in px, through the var() it names (1rem: 16 px). */
function px(name: string): number {
  const v = tokens.match(new RegExp(`\\n\\s*${name}: ([^;]+);`))![1].trim()
  const ref = v.match(/^var\((--[a-z0-9-]+)\)$/)
  if (ref) return px(ref[1])
  const len = v.match(/^([\d.]+)(rem|px)?$/)
  if (!len) throw new Error(`a length this test doesn't read: ${v}`)
  return Number(len[1]) * (len[2] === 'rem' ? 16 : 1)
}
const leading = (name: string) => Number(tokens.match(new RegExp(`\\n\\s*${name}: ([\\d.]+);`))![1])

const LINE = 'Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia)'
const MANIFEST = { version: '0.4.0', version_name: '0.4.0 (1a2b3c4d5e6f)' }

afterEach(() => vi.unstubAllGlobals())

describe('the build’s line', () => {
  it('distinguishes local Anvil from public test networks', () => {
    const local = { version: '0.4.0', local: true, networks: [{ name: 'Anvil' }] }
    expect(buildLine(local)).toBe('Winterlock 0.4.0, local build (Anvil)')
    expect(buildShort(local)).toBe('v0.4.0 · local')
  })

  it('a testnet build: the version and build identifier, then “testnet build” and its networks', () => {
    expect(buildLine({ version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA })).toBe(LINE)
    expect(buildLine({ version: '0.4.0 (1a2b3c4d5e6f)', networks: [...SEPOLIA, { name: 'OP Sepolia' }] })).toBe('Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia, OP Sepolia)')
  })

  it('a mainnet build: “mainnet build” and its networks', () => {
    expect(buildLine({ version: '0.5.0 (0f1e2d3c4b5a)', networks: MAINNETS })).toBe('Winterlock 0.5.0 (0f1e2d3c4b5a), mainnet build (Ethereum, OP Mainnet, Arbitrum One)')
  })

  it('in short, for the welcome: the version without its build identifier, then the kind of build', () => {
    expect(buildShort({ version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA })).toBe('v0.4.0 · testnet')
    expect(buildShort({ version: '0.4.0', networks: SEPOLIA })).toBe('v0.4.0 · testnet')
    expect(buildShort({ version: '0.5.0 (0f1e2d3c4b5a)', networks: MAINNETS })).toBe('v0.5.0 · mainnet')
    expect(buildShort({ networks: SEPOLIA })).toBe('Web app · testnet')
  })

  it('is where the feedback form’s details start, the browser and system after it', () => {
    const env = { version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA, userAgent: CHROME_MAC }
    expect(feedbackDetails(env)).toBe(`${buildLine(env)}; Chrome 131 on macOS`)
    expect(buildLine(env)).not.toContain('Chrome')
  })
})

describe('from the installed package', () => {
  it('the manifest’s version_name: the version and the commit it was built from', () => {
    inPanel(MANIFEST)
    expect(buildEnv().version).toBe('0.4.0 (1a2b3c4d5e6f)')
    expect(buildLine(buildEnv())).toBe(`Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (${names()})`)
    expect(buildShort(buildEnv())).toBe('v0.4.0 · testnet')
  })

  it('without a version_name, the manifest’s version alone', () => {
    inPanel({ version: '0.4.0' })
    expect(buildLine(buildEnv())).toBe(`Winterlock 0.4.0, testnet build (${names()})`)
  })

  it('outside the extension there is no manifest: the web app, a page’s own `chrome` aside', () => {
    expect(buildLine(buildEnv())).toBe(`Winterlock web app, testnet build (${names()})`)
    vi.stubGlobal('location', { protocol: 'https:', host: 'app.example', hash: '#/settings' })
    vi.stubGlobal('chrome', { runtime: { getManifest: () => ({ version: '9.9.9', version_name: '9.9.9 (not ours)' }) } })
    expect(buildEnv().version).toBeUndefined()
    expect(buildLine(buildEnv())).toBe(`Winterlock web app, testnet build (${names()})`)
    expect(buildShort(buildEnv())).toBe('Web app · testnet')
  })
})

describe('on the play page', () => {
  /** The play page's stand-in `chrome` (src/play/chrome.ts) with the play server's `build`, in a page
   * the app takes for the panel, as the play server's inExtension does (vite.play.config.ts). */
  function onPlay(build: Parameters<typeof installPanel>[0]) {
    for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
    vi.stubGlobal('location', { protocol: 'chrome-extension:', host: '127.0.0.1:5191', href: 'http://127.0.0.1:5191/?state=home', hash: '#/settings' })
    installPanel(build)
  }

  it('the app’s version, then the branch and short commit the play server started from', () => {
    onPlay({ version: '0.4.0', branch: 'play-tip', commit: '1a2b3c4' })
    expect(buildLine(buildEnv())).toBe(`Winterlock 0.4.0 (play-tip 1a2b3c4), testnet build (${names()})`)
    expect(buildShort(buildEnv())).toBe('v0.4.0 · testnet')
  })

  it('a server that tells no build gives no manifest: the web app’s line', () => {
    onPlay(null)
    expect(buildLine(buildEnv())).toBe(`Winterlock web app, testnet build (${names()})`)
  })
})

describe('the version line', () => {
  it('is named for what a tap does and the whole line it copies', () => {
    expect(versionLabel(LINE)).toBe(`Copy the version: ${LINE}`)
  })

  it('at the foot of the bar’s menu: a menu item showing the whole line, named for it, that copies it', () => {
    inPanel(MANIFEST)
    const line = buildLine(buildEnv())
    const copy = vi.fn()
    const [button] = find(expand(h(VersionButton, { line, done: false, copy, menu: true })), (n) => n.type === 'button')
    expect(button.props).toMatchObject({ type: 'button', role: 'menuitem', tabIndex: -1, class: 'menu__item menu__version', 'aria-label': `Copy the version: ${line}`, 'data-testid': 'menu-version' })
    expect(labels(button)).toEqual({ rest: line, done: 'Copied' })
    ;(button.props.onClick as () => void)()
    expect(copy).toHaveBeenCalledOnce()
    // copied: the done state, its words "Copied"
    const [done] = find(expand(h(VersionButton, { line, done: true, copy, menu: true })), (n) => n.type === 'button')
    expect(done.props.class).toBe('menu__item menu__version is-done')
  })

  it('ends the bar’s menu, under a rule of its own after Feedback, a menu item for the arrow keys; “Copied” is said beside the menu', () => {
    inPanel(MANIFEST, '#/safe/11155111/0x0000000000000000000000000000000000000001/receive')
    const line = buildLine(buildEnv())
    const screen = Screen({ title: 'Receive', children: null }) as VNode
    const [bar] = find(screen, (n) => typeof n.type === 'function' && (n.type as { name: string }).name === 'BarMenu')
    const anchor = (bar.type as (p: unknown) => Node)(bar.props)
    const [menu, said] = kids(anchor) as Node[]
    expect(menu.type).toBe(Menu)
    const foot = menu.props.foot as Node
    expect(foot.type).toBe(VersionButton)
    expect(foot.props).toMatchObject({ line, done: false, menu: true })
    expect(said.props).toMatchObject({ class: 'sr-only', 'aria-live': 'polite' })
    expect(text(said)).toBe('')
    // open (here locked: Settings and Feedback): the actions, then a rule, then the version, last
    const open = expand(Menu({ ...(menu.props as Parameters<typeof Menu>[0]), open: true }))
    const [list] = find(open, (n) => n.props.role === 'menu')
    const items = kids(list) as Node[]
    expect(items.map((li) => li.props.role)).toEqual(['none', 'none', 'separator', 'none'])
    expect(items.slice(0, 2).map(text)).toEqual(['Settings', 'Feedback'])
    expect(items[2].props.class).toBe('menu__rule')
    const [version] = find(items[3], (n) => n.type === 'button')
    expect(version.props).toMatchObject({ role: 'menuitem', 'aria-label': `Copy the version: ${line}` })
    expect(find(list, (n) => n.props.role === 'menuitem')).toHaveLength(3)
  })

  it('on the welcome: last, right under “Settings · Privacy · Feedback”, the short form alone, that copies the whole line', () => {
    inPanel(MANIFEST, '#/')
    const line = buildLine(buildEnv())
    const [body] = find(Welcome() as VNode, classed('welcome'))
    const foot = (kids(body) as Node[]).at(-1)!
    expect(foot.props.class).toBe('welcome__foot')
    const [links, version] = kids(foot) as Node[]
    expect(text(links).replace(/\s+/g, ' ')).toContain('Settings · Privacy ·')
    expect(version.type).toBe(VersionLine)
    const drawn = expand(version)
    const [button] = find(drawn, (n) => n.type === 'button')
    expect(button.props).toMatchObject({ type: 'button', class: 'version-line', 'aria-label': `Copy the version: ${line}`, 'data-testid': 'welcome-version' })
    expect(button.props.role).toBeUndefined()
    expect(labels(button)).toEqual({ rest: 'v0.4.0 · testnet', done: 'Copied' })
    const [said] = find(drawn, (n) => n.props['aria-live'] === 'polite')
    expect(said.props.class).toBe('sr-only')
  })

  it('in the design system: the smallest text step, the muted ink, “Copied” in the amber text, the menu never widened (components.css, 44 and 45)', () => {
    const menu = ruleIn(css, '.menu__version')
    for (const d of ['contain: inline-size;', 'font-size: var(--text-small);', 'line-height: var(--leading-small);', 'color: var(--text-muted);']) expect(menu).toContain(d)
    const line = ruleIn(css, '.version-line')
    for (const d of ['font-size: var(--text-small);', 'color: var(--text-muted);', 'min-height: var(--space-6);']) expect(line).toContain(d)
    expect(ruleIn(css, ':is(.version-line, .menu__version).is-done')).toContain('color: var(--text-amber);')
    // the smallest of the text sizes (the glyph sizes draw pictures, not words)
    const steps = [...tokens.matchAll(/\n\s*(--text-[a-z0-9-]+): ([\d.]+)rem;/g)].filter(([, n]) => !n.startsWith('--text-glyph')).map(([, , v]) => Number(v) * 16)
    expect(px('--text-small')).toBe(Math.min(...steps))
    // a 24 px target, the least WCAG 2.2's 2.5.8 allows
    expect(px('--space-6')).toBe(24)
  })

  it('the welcome still fits 360 × 600 px, in Chrome’s 320 px side panel too: about 596 px', () => {
    expect(ruleIn(appCss, '.welcome')).toContain('padding-bottom: var(--space-1);')
    expect(ruleIn(appCss, '.welcome__foot')).not.toContain('gap')
    // the claim in two lines at most 32 px tall, as Bricolage Grotesque sets it: --text-claim keeps its
    // longer line, "quantum and AI era.", 280 of the 288 px a 320 px screen leaves (30.4 px there)
    expect(ruleIn(appCss, '.welcome__claim')).toContain('font-size: var(--text-claim);')
    expect(tokens).toContain('--text-claim: min(var(--text-h1-floor), 9.5cqi);')
    const parts = [
      px('--mark-welcome'), // the turning mark, square
      2 * px('--text-h1-floor') * leading('--leading-h1'), // the claim
      px('--space-3') + px('--action-disc') + px('--space-2') + px('--space-9'), // the door, then the two side doors
      px('--target'), // More options
      px('--text-small') * leading('--leading-small') + px('--space-6'), // the links, then the version
    ]
    const height = px('--space-6') + parts.reduce((a, b) => a + b, 0) + (parts.length - 1) * px('--space-3') + px('--space-1')
    expect(height).toBeCloseTo(596, 0)
    expect(height).toBeLessThanOrEqual(600)
  })
})

describe('Settings', () => {
  it('is reached before setup, from the welcome’s Settings link, and after it', () => {
    expect((page('/settings', null) as VNode).type).toBe(settings.Settings)
    expect((page('/settings', {} as AdminDeviceRecord) as VNode).type).toBe(settings.Settings)
    expect(read('../src/screens/onboarding.tsx')).toContain('<a href="#/settings">Settings</a>')
  })

  it('has no panel for the version any more: it ends with this browser’s storage', () => {
    const screen = settings.Settings({}) as VNode<{ title: string; children: unknown }>
    expect(screen.type).toBe(Screen)
    expect(screen.props.title).toBe('Settings')
    expect(([screen.props.children].flat() as VNode[]).at(-1)?.type).toBe(BrowserStorage)
    expect(Object.keys(settings)).not.toContain('ExtensionVersion')
    expect(read('../src/screens/settings.tsx')).not.toMatch(/Extension version|extension-version/)
  })
})

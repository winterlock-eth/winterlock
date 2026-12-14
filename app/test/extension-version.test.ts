// The installed extension's version and build in Settings (#142): the line Settings and the feedback
// form share (feedback.tsx, buildLine), from the manifest's version_name, else its version, and none
// outside the extension; on the play page, the play server's build; Settings reached before setup
// and after it, the line last, on its own with its Copy button. Nothing here renders preact: the
// hooks are a first render's, without its effects, so the components are called as functions and
// their trees walked.

import { readFileSync } from 'node:fs'
import type { VNode } from 'preact'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { page } from '../src/app'
import { buildEnv, buildLine, feedbackDetails } from '../src/feedback'
import { enabledChains } from '../src/lib/chains'
import type { AdminDeviceRecord } from '../src/lib/db'
import { installPanel } from '../src/play/chrome'
import { ExtensionVersion, Settings } from '../src/screens/settings'
import { CopyButton, Screen } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useRef: (current: unknown) => ({ current }),
  useContext: () => ({ env: {} }),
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

/** The side panel's page, with the extension's manifest `manifest`. */
function inPanel(manifest: { version: string; version_name?: string }) {
  vi.stubGlobal('location', { protocol: 'chrome-extension:', host: 'abcdefghijklmnop', hash: '#/settings' })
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

/** A CSS rule of the design system's copy (design/components.css), its declarations. */
const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

afterEach(() => vi.unstubAllGlobals())

describe('the build’s line', () => {
  it('a testnet build: the version and build identifier, then “testnet build” and its networks', () => {
    expect(buildLine({ version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA })).toBe('Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia)')
    expect(buildLine({ version: '0.4.0 (1a2b3c4d5e6f)', networks: [...SEPOLIA, { name: 'OP Sepolia' }] })).toBe('Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia, OP Sepolia)')
  })

  it('a mainnet build: “mainnet build” and its networks', () => {
    expect(buildLine({ version: '0.5.0 (0f1e2d3c4b5a)', networks: MAINNETS })).toBe('Winterlock 0.5.0 (0f1e2d3c4b5a), mainnet build (Ethereum, OP Mainnet, Arbitrum One)')
  })

  it('is where the feedback form’s details start, the browser and system after it', () => {
    const env = { version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA, userAgent: CHROME_MAC }
    expect(feedbackDetails(env)).toBe(`${buildLine(env)}; Chrome 131 on macOS`)
    expect(buildLine(env)).not.toContain('Chrome')
  })
})

describe('from the installed package', () => {
  it('the manifest’s version_name: the version and the commit it was built from', () => {
    inPanel({ version: '0.4.0', version_name: '0.4.0 (1a2b3c4d5e6f)' })
    expect(buildEnv().version).toBe('0.4.0 (1a2b3c4d5e6f)')
    expect(buildLine(buildEnv())).toBe(`Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (${names()})`)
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
  })

  it('a server that tells no build gives no manifest: the web app’s line', () => {
    onPlay(null)
    expect(buildLine(buildEnv())).toBe(`Winterlock web app, testnet build (${names()})`)
  })
})

describe('Settings', () => {
  it('is reached before setup, from the welcome’s Settings link, and after it', () => {
    expect((page('/settings', null) as VNode).type).toBe(Settings)
    expect((page('/settings', {} as AdminDeviceRecord) as VNode).type).toBe(Settings)
    expect(readFileSync(new URL('../src/screens/onboarding.tsx', import.meta.url), 'utf8')).toContain('<a href="#/settings">Settings</a>')
  })

  it('ends with the extension’s version', () => {
    const screen = Settings({}) as VNode<{ title: string; children: unknown }>
    expect(screen.type).toBe(Screen)
    expect(screen.props.title).toBe('Settings')
    expect(([screen.props.children].flat() as VNode[]).at(-1)?.type).toBe(ExtensionVersion)
  })

  it('the line under its heading, alone in its element, with a Copy button that copies it alone', () => {
    inPanel({ version: '0.4.0', version_name: '0.4.0 (1a2b3c4d5e6f)' })
    const line = `Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (${names()})`
    const tree = expand(ExtensionVersion())
    expect(isNode(tree) && tree.props['data-testid']).toBe('extension-version-panel')
    expect(text(find(tree, (n) => n.type === 'h2'))).toBe('Extension version')
    const [value] = find(tree, (n) => n.props['data-testid'] === 'extension-version')
    expect(value.type).toBe('p')
    expect(text(value)).toBe(line)
    const [copy] = find(tree, (n) => n.type === CopyButton)
    expect(copy.props).toMatchObject({ text: line, testid: 'extension-version-copy' })
    // the heading, the line and the Copy button: no Safe's version, no address
    expect(text(tree)).toBe(`Extension version${line}`)
  })

  it('in the 320 px side panel the line wraps, the Copy button under it (design/components.css, 10)', () => {
    expect(rule('.addr__row')).toContain('flex-wrap: wrap;')
    for (const d of ['min-width: 0;', 'overflow-wrap: anywhere;']) expect(rule('.addr__value')).toContain(d)
    expect(rule('.addr__copy')).toContain('flex: none;')
  })
})

// The extension's APIs as the side panel sees them, in a normal tab: enough for the app to run as
// the panel (lib/extension.ts's inExtension answers yes on the play server, vite.play.config.ts).
// storage.session keeps the unlocked key in this page's memory, as the extension does; a site's
// request comes in through runtime.onMessage, as content.js passes one on. The play page has no
// tabs: a state may stand a site in this window's active tab (activeTabAt), whose content script
// says "here" when the panel asks, for the site bar (lib/site-here.ts).

import { DAPP } from '../lib/dapp-ext'
import { HERE, WHERE } from '../lib/site-here'

type Listener = (...args: any[]) => unknown

function event() {
  const listeners = new Set<Listener>()
  return {
    listeners,
    addListener: (f: Listener) => void listeners.add(f),
    removeListener: (f: Listener) => void listeners.delete(f),
    hasListener: (f: Listener) => listeners.has(f),
  }
}

const onMessage = event()
const onActivated = event()

/** The one tab of the play page's window, where a site's requests come from (siteAsks), and the
 * site in it, if a state stands one there (activeTabAt). */
const TAB = 7
let tabSite: string | null = null

/** The sender of a message from the tab's page, as the browser gives it to the panel. */
const tabSender = (origin: string) => ({ tab: { id: TAB, windowId: 1 }, frameId: 0, origin, url: `${origin}/` })

/** Stands `origin`'s page in the window's active tab (null: no tab), as a state's seed does before
 * the panel opens; with the panel open, the tab is activated again, so the panel asks it. */
export function activeTabAt(origin: string | null) {
  tabSite = origin
  for (const f of onActivated.listeners) f({ tabId: TAB, windowId: 1 })
}

/** The tab's content script: asked where it is, its page says "here" (extension/content.js). */
function tabMessage(id: number, m: { type?: unknown } | null) {
  if (id !== TAB || m?.type !== WHERE || !tabSite) return
  const sender = tabSender(tabSite)
  queueMicrotask(() => {
    for (const f of onMessage.listeners) f({ type: HERE }, sender, () => {})
  })
}

/** What the play server started from (vite.play.config.ts, __PLAY_BUILD__): the app's version
 * (package.json), the branch and its short commit. */
export type PlayBuild = { version: string; branch: string; commit: string }

/** Installs the stand-in `chrome`; the app's lib/extension.ts then takes this page for the panel.
 * Its manifest names the play server's build where the extension's names its commit, so the
 * version at the foot of the bar's menu reads "Winterlock 0.4.0 (play-tip 1a2b3c4), …" and the
 * welcome's "v0.4.0 · testnet" (feedback.tsx, buildEnv); a server that tells no build gives no
 * manifest. */
export function installPanel(build: PlayBuild | null) {
  const session = new Map<string, unknown>()
  const onChanged = event()
  const changed = (changes: Record<string, { oldValue?: unknown; newValue?: unknown }>) =>
    queueMicrotask(() => {
      for (const f of onChanged.listeners) f(changes, 'session')
    })
  const keys = (k: string | string[] | null | undefined) => (k == null ? [...session.keys()] : Array.isArray(k) ? k : [k])
  const chrome = {
    runtime: {
      id: 'winterlock-play',
      onMessage,
      sendMessage: async () => undefined,
      getURL: (p: string) => new URL(p, location.href).href,
      ...(build && { getManifest: () => ({ version: build.version, version_name: `${build.version} (${build.branch} ${build.commit})` }) }),
    },
    storage: {
      session: {
        get: async (k?: string | string[]) => Object.fromEntries(keys(k).filter((x) => session.has(x)).map((x) => [x, session.get(x)])),
        set: async (o: Record<string, unknown>) => {
          const c = Object.fromEntries(Object.entries(o).map(([k, v]) => [k, { oldValue: session.get(k), newValue: v }]))
          for (const [k, v] of Object.entries(o)) session.set(k, v)
          changed(c)
        },
        remove: async (k: string | string[]) => {
          const c = Object.fromEntries(keys(k).map((x) => [x, { oldValue: session.get(x) }]))
          for (const x of keys(k)) session.delete(x)
          changed(c)
        },
      },
      onChanged,
    },
    alarms: { create: async () => undefined, clear: async () => true },
    // undefined: this page is in no tab, so it is the side panel (lib/extension.ts, inPanel)
    tabs: {
      getCurrent: async () => undefined,
      query: async () => (tabSite ? [{ id: TAB, windowId: 1, active: true }] : []),
      sendMessage: async (id: number, m: { type?: unknown } | null) => tabMessage(id, m),
      onRemoved: event(),
      onUpdated: event(),
      onActivated,
    },
    windows: {
      getCurrent: async () => ({ id: 1 }),
      create: async () => {
        throw new Error('The play page opens no windows.')
      },
      remove: async () => undefined,
      onRemoved: event(),
    },
  }
  // an assignment: Chrome's own window.chrome is writable but may not be configurable
  Object.assign(globalThis, { chrome, __WINTERLOCK_PLAY_PANEL__: true })
  // lib/extension.ts's ext() takes `browser` first when it has a runtime: a page global of that name
  // (another extension's script in the page can leave one) would hide the stand-in, its
  // storage.session with it, and every seeded state would open locked
  const g = globalThis as any
  try {
    g.browser = chrome
  } catch {
    Object.defineProperty(g, 'browser', { value: chrome, configurable: true, writable: true })
  }
}

/** A page of `origin` in this window's tab 7 asks the panel, as content.js passes it on. Waits
 * until the panel listens (lib/dapp-ext.ts, startDapps); resolves with the panel's answer. */
export async function siteAsks(origin: string, method: string, params: unknown[] = []): Promise<unknown> {
  for (let i = 0; !onMessage.listeners.size; i++) {
    if (i > 200) throw new Error('the panel never listened for sites')
    await new Promise((r) => setTimeout(r, 50))
  }
  const sender = tabSender(origin)
  return new Promise((resolve) => {
    for (const f of onMessage.listeners) f({ type: DAPP, method, params }, sender, resolve)
  })
}

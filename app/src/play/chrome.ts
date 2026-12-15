// The extension's APIs as the side panel sees them, in a normal tab: enough for the app to run as
// the panel (lib/extension.ts's inExtension answers yes on the play server, vite.play.config.ts).
// storage.session keeps the unlocked key in this page's memory, as the extension does; a site's
// request comes in through runtime.onMessage, as content.js passes one on. The play page has no
// tabs: a state may stand a site in this window's active tab (activeTabAt), whose content script
// says "here" when the panel asks, for the site bar (lib/site-here.ts); the tab's favicon is a data:
// URL, as Firefox gives one, a made-up icon of two colours and a dot. A real site the play page
// knows (REAL_ICONS: Uniswap) comes as in Chrome instead: its tab gives no favicon, and the stand-in's
// favicon cache (the manifest's "favicon" permission, runtime.getURL's /_favicon/) answers with the
// URL of the favicon the site itself serves, which the browser loads from the site at run time, so
// the icon is the site's own and no copy of it is kept here.
//
// The extension's own background script (extension/background.js) runs here too, on a `chrome` of
// its own that shares storage, alarms, permissions and the toolbar icon with the panel's: the
// panel's runtime.sendMessage reaches it, as it does in the extension, so the count of what waits
// (lib/waiting-badge.ts) is the real script's. No alarm fires, so it counts only what the panel's
// own queue reads found, and tells nothing. The toolbar icon (action) keeps its count and title for
// the play page's bar (main.tsx, TOOLBAR). The browser refuses the notifications permission, as
// when a person blocks it, unless a state's seed allows it (browserAllows).

import BACKGROUND from '../../extension/background.js?raw'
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

/** The tab's favicon: made up for the play page, two colours and a dot, so the site bar's looks of
 * it (full colour, grey, tinted) differ. */
const TAB_ICON =
  "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='6' fill='%23ff6a00'/%3E%3Cpath d='M32 0v32H0z' fill='%230a66ff'/%3E%3Ccircle cx='16' cy='16' r='7' fill='%23fff'/%3E%3C/svg%3E"

/** Uniswap's web app, a real site for the site bar's states. */
export const UNISWAP = 'https://app.uniswap.org'

/** The favicon each real site serves, as its page's <link rel="shortcut icon"> names it (read 15 Dec
 * 2026): loaded from there by the browser, never kept in the repository. */
export const REAL_ICONS: Record<string, string> = { [UNISWAP]: 'https://cdn.app.uniswap.org/favicon.png' }

/** The sender of a message from the tab's page, as the browser gives it to the panel: a real site's
 * tab with no favicon, as Chrome's, so the panel asks the favicon cache. */
const tabSender = (origin: string) => ({ tab: { id: TAB, windowId: 1, favIconUrl: REAL_ICONS[origin] ? undefined : TAB_ICON }, frameId: 0, origin, url: `${origin}/` })

/** Chrome's favicon cache (chrome-extension://<id>/_favicon/?pageUrl=…), played: a real site's own
 * favicon URL; any other page's an address on the play server that serves no icon, so the bar draws
 * the letter disc. */
function favicon(path: string): string {
  const page = new URLSearchParams(path.slice(path.indexOf('?') + 1)).get('pageUrl') ?? ''
  return REAL_ICONS[page] ?? new URL(path, location.href).href
}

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

/** Whether the browser grants a permission the panel asks for (permissions.request): a state's seed
 * allows it, after installPanel. */
let allows = false
export function browserAllows(yes: boolean) {
  allows = yes
}

/** The toolbar icon as background.js last drew it: its count ('' for none) and its title. */
export const toolbar = { text: '', title: '' }
/** The frame's word to the play page's bar when the toolbar icon changes (main.tsx). */
export const TOOLBAR = 'play:toolbar'

/** The toolbar icon (action), as background.js draws it; each change goes to the play page's bar,
 * where the frame has one. */
function action() {
  const tell = () => {
    if (typeof window !== 'undefined' && window.parent !== window) window.parent.postMessage({ type: TOOLBAR, ...toolbar }, location.origin)
  }
  return {
    setBadgeText: async (o: { text: string }) => {
      toolbar.text = o.text
      tell()
    },
    setTitle: async (o: { title: string }) => {
      toolbar.title = o.title
      tell()
    },
    setBadgeBackgroundColor: async () => undefined,
    setBadgeTextColor: async () => undefined,
  }
}

/** A storage area kept in this page's memory, whose changes go to `onChanged` under `area`. */
function area(name: 'session' | 'local', onChanged: ReturnType<typeof event>) {
  const store = new Map<string, unknown>()
  const changed = (changes: Record<string, { oldValue?: unknown; newValue?: unknown }>) =>
    queueMicrotask(() => {
      for (const f of onChanged.listeners) f(changes, name)
    })
  const keys = (k: string | string[] | null | undefined) => (k == null ? [...store.keys()] : Array.isArray(k) ? k : [k])
  return {
    get: async (k?: string | string[] | null) => Object.fromEntries(keys(k).filter((x) => store.has(x)).map((x) => [x, store.get(x)])),
    set: async (o: Record<string, unknown>) => {
      const c = Object.fromEntries(Object.entries(o).map(([k, v]) => [k, { oldValue: store.get(k), newValue: v }]))
      for (const [k, v] of Object.entries(o)) store.set(k, v)
      changed(c)
    },
    remove: async (k: string | string[]) => {
      const c = Object.fromEntries(keys(k).map((x) => [x, { oldValue: store.get(x) }]))
      for (const x of keys(k)) store.delete(x)
      changed(c)
    },
  }
}

/** The optional permissions the browser granted, as the extension asks for them (lib/waiting-badge.ts):
 * granted where the browser allows (browserAllows). */
function permissions() {
  const granted = new Set<string>()
  const named = (p: { permissions?: string[] }) => p?.permissions ?? []
  return {
    contains: async (p: { permissions?: string[] }) => named(p).every((x) => granted.has(x)),
    request: async (p: { permissions?: string[] }) => {
      if (!allows) return false
      for (const x of named(p)) granted.add(x)
      return true
    },
    remove: async (p: { permissions?: string[] }) => {
      for (const x of named(p)) granted.delete(x)
      return true
    },
    onAdded: event(),
    onRemoved: event(),
  }
}

/** What the play server started from (vite.play.config.ts, __PLAY_BUILD__): the app's version
 * (package.json), the branch and its short commit. */
export type PlayBuild = { version: string; branch: string; commit: string }

/** Installs the stand-in `chrome`; the app's lib/extension.ts then takes this page for the panel.
 * Its manifest asks for the "favicon" permission, as the Chrome build's does, and names the play
 * server's build where the extension's names its commit, so the version at the foot of the bar's
 * menu reads "Winterlock 0.4.0 (play-tip 1a2b3c4), …" and the welcome's "v0.4.0 · testnet"
 * (feedback.tsx, buildEnv); a server that tells no build gives a manifest with no version. */
export function installPanel(build: PlayBuild | null) {
  allows = false
  Object.assign(toolbar, { text: '', title: '' })
  const onChanged = event()
  const storage = { session: area('session', onChanged), local: area('local', onChanged), onChanged }
  // no alarm fires: the lock's and the count's are asked for and kept by no one
  const alarms = { create: async () => undefined, clear: async () => true, get: async () => undefined, onAlarm: event() }
  const shared = { storage, alarms, permissions: permissions(), action: action() }
  // the background's own end of runtime messages: the panel's sendMessage reaches it, with the
  // background's reply where it gives one
  const toBackground = event()
  const runtime = {
    id: 'winterlock-play',
    getURL: (p: string) => (p.startsWith('/_favicon/') ? favicon(p) : new URL(p, location.href).href),
    getManifest: () => ({ permissions: ['favicon'], ...(build && { version: build.version, version_name: `${build.version} (${build.branch} ${build.commit})` }) }),
  }
  const chrome = {
    runtime: {
      ...runtime,
      onMessage,
      sendMessage: (m: unknown) =>
        new Promise((reply) => {
          let waits = false
          for (const f of toBackground.listeners) if (f(m, { id: runtime.id, url: location.href }, reply) === true) waits = true
          if (!waits) reply(undefined)
        }),
    },
    ...shared,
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
  // the extension's background script, its `chrome` this one; what it keeps (in its own IndexedDB
  // database) starts empty in each state
  indexedDB.deleteDatabase('winterlock-waiting')
  const background = {
    runtime: { ...runtime, onMessage: toBackground, sendMessage: async () => undefined },
    ...shared,
    sidePanel: { setPanelBehavior: async () => undefined, open: async () => undefined },
  }
  new Function('chrome', BACKGROUND)(background)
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

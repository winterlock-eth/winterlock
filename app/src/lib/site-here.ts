// The site in the active tab of the side panel's window (#181), for the site bar
// (screens/site-bar.tsx). The panel can't read a tab's URL: the manifest asks for no tabs, activeTab
// or host permission. So each page's content script says "here" (extension/content.js), a message
// that carries nothing, and the panel keeps a map of tab to site from the browser's own word for the
// sender (MessageSender.origin, as a site's requests are known by: lib/dapp-ext.ts, siteOf), never
// from what a page says. A content script says "here" when the panel asks (WHERE), and by itself
// only when the browser shows its page again without loading it (back or forward from its cache, a
// prerendered page shown), so a page that loads or a tab switch wakes nothing while no panel is open.
//
// The panel follows its own window's tabs: on its start it asks each of them; a tab activated is
// the one the bar shows, asked if its site isn't known; a page that starts loading loses its site
// until it says "here" again, and is asked once it has loaded (its content script runs from the
// document's start, so it is there to answer); a closed tab goes. Another window's
// tabs are that window's panel's. A tab opened before the extension was installed has no content
// script, so it shows nothing until it reloads. The same works in Firefox's sidebar.
//
// The site's icon comes from the browser too, never fetched from the site: in Firefox the tab's own
// favicon, which it gives as a data: URL (MessageSender.tab.favIconUrl, and tabs.onUpdated as it
// changes), as the content script's sites are the add-on's host permissions; in Chrome, which gives
// neither without the "tabs" permission, its favicon cache for the site's origin
// (chrome-extension://<id>/_favicon/, with the "favicon" permission, read from the browser's own
// store). Where there is neither, the bar draws a letter disc.
//
// How the bar draws the icon while its looks are compared (Q74), and which icon its Disconnect takes,
// are settings only the play page sets (site:iconLook and site:disconnectLook, below).

import { setting } from './db'
import { siteOf } from './dapp-ext'
import { ext, inPanel } from './extension'

/** A content script to the panel: the panel asked, or its page is shown again. */
export const HERE = 'winterlock:here'
/** The panel to a tab's content script: say "here". */
export const WHERE = 'winterlock:where'

/** Who sent a message, as the browser says (runtime.MessageSender). */
export interface Sender {
  tab?: { id?: number; windowId?: number; favIconUrl?: string }
  frameId?: number
  origin?: string
  url?: string
}

/** The biggest favicon kept, as a data: URL. */
const ICON_MAX = 256 * 1024

/** A tab's favicon as the browser gives it, where it is an image in a data: URL (Firefox's): one the
 * panel shows without fetching anything. Any other (a site's URL) is none. */
export function tabIcon(url: unknown): string | null {
  return typeof url === 'string' && url.length <= ICON_MAX && /^data:image\/[a-z0-9.+-]+[;,]/i.test(url) ? url : null
}

/** One window's tabs and the site each shows, and which of them is active. */
export class TabSites {
  private sites = new Map<number, { origin: string; icon: string | null }>()
  active: number | null = null

  constructor(readonly windowId: number) {}

  /** The site in the active tab, or null: no active tab known, or no word from it (a page without
   * the content script, one between two pages, or one whose origin is opaque). */
  get here(): string | null {
    return this.active === null ? null : (this.sites.get(this.active)?.origin ?? null)
  }

  /** The active tab's favicon as the browser gave it (tabIcon), or null. */
  get hereIcon(): string | null {
    return this.active === null ? null : (this.sites.get(this.active)?.icon ?? null)
  }

  /** A content script's "here": its tab's top frame, in this window. The site is the browser's
   * word for the sender, whatever the message holds, and so is its favicon: the sender's tab's. */
  heard(sender: Sender): void {
    const tab = sender?.tab
    if (!tab || typeof tab.id !== 'number' || tab.windowId !== this.windowId || sender.frameId !== 0) return
    const origin = siteOf(sender)
    const before = this.sites.get(tab.id)
    if (origin) this.sites.set(tab.id, { origin, icon: tabIcon(tab.favIconUrl) ?? (before?.origin === origin ? before.icon : null) })
    else this.sites.delete(tab.id)
  }

  /** A tab of a window was activated: in this one, the bar shows its site. Whether to ask it where
   * it is: its site isn't known yet. */
  activated(info: { tabId: number; windowId: number }): boolean {
    if (info?.windowId !== this.windowId) return false
    this.active = info.tabId
    return !this.sites.has(info.tabId)
  }

  /** A tab's page changed: one that starts loading loses its site until its new page says "here";
   * a new favicon is its site's (Firefox says so here); whether to ask it where it is: it has
   * finished loading. */
  updated(tabId: number, info: { status?: string; favIconUrl?: string }): boolean {
    if (info?.status === 'loading') this.sites.delete(tabId)
    else if (info?.favIconUrl !== undefined) {
      const s = this.sites.get(tabId)
      if (s) s.icon = tabIcon(info.favIconUrl)
    }
    return info?.status === 'complete'
  }

  /** A tab was closed. */
  removed(tabId: number): void {
    this.sites.delete(tabId)
    if (this.active === tabId) this.active = null
  }
}

let tabs: TabSites | null = null
let shown: string | null = null
const watchers = new Set<() => void>()

/** Tells the watchers when the active tab's site or its favicon changes. */
function notify() {
  const now = tabs?.here ? `${tabs.here} ${tabs.hereIcon ?? ''}` : null
  if (now === shown) return
  shown = now
  for (const f of watchers) f()
}

/** The site in the active tab of the panel's window, or null (none, or not in the side panel). */
export const activeSite = (): string | null => tabs?.here ?? null

/** Chrome's favicon of `origin` from its own cache, where the extension has the "favicon"
 * permission (Firefox has no such permission); null elsewhere. */
export function cachedIcon(origin: string): string | null {
  const c = ext()
  const permissions: unknown = c?.runtime?.getManifest?.()?.permissions
  if (!c?.runtime?.getURL || !Array.isArray(permissions) || !permissions.includes('favicon')) return null
  return c.runtime.getURL(`/_favicon/?${new URLSearchParams({ pageUrl: origin, size: '32' })}`)
}

/** The favicon of the active tab's site, from the browser: the tab's own where it gave one, else its
 * cache's; null where there is neither (the bar draws a letter disc). */
export function activeIcon(): string | null {
  const origin = tabs?.here
  return origin ? (tabs!.hereIcon ?? cachedIcon(origin)) : null
}

/** Calls `f` when the active tab's site or its favicon changes; returns the way to stop. */
export function watchActiveSite(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

/** In the side panel: follows its window's tabs from now on, and asks each where it is. Returns a
 * function that stops it. Elsewhere (the web app, an extension tab) it does nothing. */
export async function startSiteHere(): Promise<() => void> {
  const c = ext()
  if (!c?.runtime?.onMessage || !c.tabs?.onActivated || !c.tabs?.query || !c.windows?.getCurrent || !(await inPanel())) return () => {}
  const t = new TabSites((await c.windows.getCurrent()).id)
  tabs = t
  /** asks a tab's content script to say "here"; a tab without one doesn't answer */
  const ask = (tabId: number) => {
    Promise.resolve()
      .then(() => c.tabs.sendMessage(tabId, { type: WHERE }))
      .catch(() => {})
  }
  const onMessage = (m: { type?: unknown } | null, sender: Sender) => {
    if (m?.type !== HERE) return
    t.heard(sender)
    notify()
  }
  const onActivated = (info: { tabId: number; windowId: number }) => {
    if (t.activated(info)) ask(info.tabId)
    notify()
  }
  const onUpdated = (tabId: number, info: { status?: string; favIconUrl?: string }, tab?: { windowId?: number }) => {
    if (tab && typeof tab.windowId === 'number' && tab.windowId !== t.windowId) return
    if (t.updated(tabId, info)) ask(tabId)
    notify()
  }
  const onRemoved = (tabId: number) => {
    t.removed(tabId)
    notify()
  }
  c.runtime.onMessage.addListener(onMessage)
  c.tabs.onActivated.addListener(onActivated)
  c.tabs.onUpdated?.addListener(onUpdated)
  c.tabs.onRemoved?.addListener(onRemoved)
  // the window's tabs now: the active one, unless one was activated meanwhile, and each asked
  Promise.resolve()
    .then(() => c.tabs.query({ windowId: t.windowId }))
    .then(
      (list: { id?: number; active?: boolean }[]) => {
        for (const x of list ?? []) {
          if (typeof x.id !== 'number') continue
          if (x.active && t.active === null) t.active = x.id
          ask(x.id)
        }
        notify()
      },
      () => {},
    )
  return () => {
    c.runtime.onMessage.removeListener(onMessage)
    c.tabs.onActivated.removeListener(onActivated)
    c.tabs.onUpdated?.removeListener(onUpdated)
    c.tabs.onRemoved?.removeListener(onRemoved)
    if (tabs === t) tabs = null
    notify()
  }
}

/** How the site bar draws the site's icon (Q74): the favicon in full colour, in grey, tinted in the
 * duotone, or a letter disc in its place. */
export type IconLook = 'colour' | 'grey' | 'tint' | 'letter'

const LOOKS: readonly IconLook[] = ['colour', 'grey', 'tint', 'letter']

/** The setting that chooses it, while the looks are compared: nothing in the app sets it; the play
 * page seeds it. */
export const ICON_LOOK_KEY = 'site:iconLook'

/** How this browser draws the site's icon: as the setting says, else in full colour. */
export async function iconLook(db: IDBDatabase): Promise<IconLook> {
  const v = await setting<unknown>(db, ICON_LOOK_KEY)
  return LOOKS.includes(v as IconLook) ? (v as IconLook) : 'colour'
}

/** The site bar's Disconnect icon while three are compared (Max, 15 Dec): the link broken in two
 * (site-disconnect), the exit (an arrow leaving a box, as MetaMask's connection bar and RainbowKit
 * draw it), power (as Uniswap's app and extension draw it) or a plug pulled from its socket. */
export type DisconnectLook = 'link' | 'exit' | 'power' | 'plug'

const DISCONNECT_LOOKS: readonly DisconnectLook[] = ['link', 'exit', 'power', 'plug']

/** The setting that chooses it, while they are compared: nothing in the app sets it; the play page
 * seeds it. */
export const DISCONNECT_LOOK_KEY = 'site:disconnectLook'

/** Which Disconnect icon this browser draws: as the setting says, else the link broken in two. */
export async function disconnectLook(db: IDBDatabase): Promise<DisconnectLook> {
  const v = await setting<unknown>(db, DISCONNECT_LOOK_KEY)
  return DISCONNECT_LOOKS.includes(v as DisconnectLook) ? (v as DisconnectLook) : 'link'
}

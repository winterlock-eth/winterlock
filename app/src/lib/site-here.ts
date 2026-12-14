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
// Where the bar stands while its two positions are compared (#181, Q33) is a setting only the play
// page sets (site:barPlace, barPlace below): under the screen bar, or at the screen's foot.

import { setting } from './db'
import { siteOf } from './dapp-ext'
import { ext, inPanel } from './extension'

/** A content script to the panel: the panel asked, or its page is shown again. */
export const HERE = 'winterlock:here'
/** The panel to a tab's content script: say "here". */
export const WHERE = 'winterlock:where'

/** Who sent a message, as the browser says (runtime.MessageSender). */
export interface Sender {
  tab?: { id?: number; windowId?: number }
  frameId?: number
  origin?: string
  url?: string
}

/** One window's tabs and the site each shows, and which of them is active. */
export class TabSites {
  private sites = new Map<number, string>()
  active: number | null = null

  constructor(readonly windowId: number) {}

  /** The site in the active tab, or null: no active tab known, or no word from it (a page without
   * the content script, one between two pages, or one whose origin is opaque). */
  get here(): string | null {
    return this.active === null ? null : (this.sites.get(this.active) ?? null)
  }

  /** A content script's "here": its tab's top frame, in this window. The site is the browser's
   * word for the sender, whatever the message holds. */
  heard(sender: Sender): void {
    const tab = sender?.tab
    if (!tab || typeof tab.id !== 'number' || tab.windowId !== this.windowId || sender.frameId !== 0) return
    const origin = siteOf(sender)
    if (origin) this.sites.set(tab.id, origin)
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
   * whether to ask it where it is: it has finished loading. */
  updated(tabId: number, info: { status?: string }): boolean {
    if (info?.status === 'loading') this.sites.delete(tabId)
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

/** Tells the watchers when the active tab's site changes. */
function notify() {
  const now = tabs?.here ?? null
  if (now === shown) return
  shown = now
  for (const f of watchers) f()
}

/** The site in the active tab of the panel's window, or null (none, or not in the side panel). */
export const activeSite = (): string | null => tabs?.here ?? null

/** Calls `f` when the active tab's site changes; returns the way to stop. */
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
  const onUpdated = (tabId: number, info: { status?: string }, tab?: { windowId?: number }) => {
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

/** Where the site bar stands (#181, Q33): under the screen bar, or at the screen's foot. */
export type SitePlace = 'top' | 'foot'

/** The setting that chooses it, while the two are compared: nothing in the app sets it; the play
 * page seeds it. */
export const BAR_PLACE_KEY = 'site:barPlace'

/** Where this browser shows the site bar: at the foot where the setting says so, else on top. */
export async function barPlace(db: IDBDatabase): Promise<SitePlace> {
  return (await setting<unknown>(db, BAR_PLACE_KEY)) === 'foot' ? 'foot' : 'top'
}

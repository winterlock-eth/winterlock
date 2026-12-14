// The site in the side panel's active tab (lib/site-here.ts, #181), in Node: the map of tab to site
// kept from the browser's word for each sender, following tab switches, pages that load, tabs that
// close and only the panel's own window; the panel's start; the setting that places the site bar;
// and the content script that says "here" (extension/content.js).

import { readFileSync } from 'node:fs'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { putSetting } from '../src/lib/db'
import { BAR_PLACE_KEY, HERE, TabSites, WHERE, activeSite, barPlace, startSiteHere, watchActiveSite } from '../src/lib/site-here'
import { freshDb } from './helpers'

const SITE = 'https://app.example.org'
const OTHER = 'https://other.example'

type Listener = (...a: any[]) => unknown
const event = () => {
  const listeners = new Set<Listener>()
  return { listeners, addListener: (f: Listener) => void listeners.add(f), removeListener: (f: Listener) => void listeners.delete(f), fire: (...a: unknown[]) => [...listeners].forEach((f) => f(...a)) }
}

/** The extension around a side panel in window 1, its tabs and their pages: each page's content
 * script says "here" when asked, as content.js does; `sites` is each tab's origin as the browser
 * names it (none: no content script there). */
function fakePanel(opts: { tabs: { id: number; active?: boolean }[]; sites: Record<number, string>; inTab?: boolean }) {
  const onMessage = event()
  const onActivated = event()
  const onUpdated = event()
  const onRemoved = event()
  const asked: number[] = []
  const say = (tabId: number, windowId = 1, frameId = 0, origin = opts.sites[tabId], body: object = {}) => onMessage.fire({ type: HERE, ...body }, { tab: { id: tabId, windowId }, frameId, origin, url: origin && `${origin}/somewhere?x=1` }, () => {})
  ;(globalThis as any).location = { protocol: 'chrome-extension:', hash: '' }
  ;(globalThis as any).chrome = {
    runtime: { onMessage },
    tabs: {
      getCurrent: async () => (opts.inTab ? { id: 99 } : undefined),
      query: async (q: { windowId?: number }) => (q.windowId === 1 ? opts.tabs.map((t) => ({ ...t, windowId: 1 })) : []),
      sendMessage: async (tabId: number, m: { type: string }) => {
        if (m.type !== WHERE) return
        asked.push(tabId)
        if (!opts.sites[tabId]) throw new Error('Could not establish connection. Receiving end does not exist.')
        queueMicrotask(() => say(tabId))
      },
      onActivated,
      onUpdated,
      onRemoved,
    },
    windows: { getCurrent: async () => ({ id: 1 }) },
  }
  return { onMessage, onActivated, onUpdated, onRemoved, asked, say, sites: opts.sites, listeners: () => onMessage.listeners.size + onActivated.listeners.size + onUpdated.listeners.size + onRemoved.listeners.size }
}

afterEach(() => {
  delete (globalThis as any).chrome
  delete (globalThis as any).location
})

describe('the map of tab to site', () => {
  it('takes a tab’s site from the browser’s word for its top frame, in its own window only', () => {
    const t = new TabSites(1)
    t.activated({ tabId: 5, windowId: 1 })
    expect(t.here).toBeNull()
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: SITE })
    expect(t.here).toBe(SITE)
    // a frame inside the page isn't the site; another window's tab is that window's panel's
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 2, origin: OTHER })
    t.heard({ tab: { id: 5, windowId: 2 }, frameId: 0, origin: OTHER })
    t.heard({ frameId: 0, origin: OTHER })
    expect(t.here).toBe(SITE)
    // where a browser gives no origin, the sender's URL's origin, as a site's requests are known by
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, url: `${OTHER}/swap?x=1` })
    expect(t.here).toBe(OTHER)
    // an opaque origin is no site
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: 'null' })
    expect(t.here).toBeNull()
  })

  it('follows the tab activated in its window, and asks one it hasn’t heard from', () => {
    const t = new TabSites(1)
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: SITE })
    t.heard({ tab: { id: 6, windowId: 1 }, frameId: 0, origin: OTHER })
    expect(t.activated({ tabId: 6, windowId: 1 })).toBe(false)
    expect(t.here).toBe(OTHER)
    expect(t.activated({ tabId: 5, windowId: 1 })).toBe(false)
    expect(t.here).toBe(SITE)
    // a tab activated in another window changes nothing here
    expect(t.activated({ tabId: 6, windowId: 2 })).toBe(false)
    expect(t.here).toBe(SITE)
    // a tab not heard from: asked, and nothing shown until it answers
    expect(t.activated({ tabId: 8, windowId: 1 })).toBe(true)
    expect(t.here).toBeNull()
  })

  it('forgets a page that starts loading until its new page says where it is, and asks it once loaded', () => {
    const t = new TabSites(1)
    t.activated({ tabId: 5, windowId: 1 })
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: SITE })
    expect(t.updated(5, { status: 'loading' })).toBe(false)
    expect(t.here).toBeNull()
    expect(t.updated(5, {})).toBe(false)
    expect(t.updated(5, { status: 'complete' })).toBe(true)
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: OTHER })
    expect(t.here).toBe(OTHER)
  })

  it('forgets a closed tab; the active one closed, no site', () => {
    const t = new TabSites(1)
    t.heard({ tab: { id: 5, windowId: 1 }, frameId: 0, origin: SITE })
    t.heard({ tab: { id: 6, windowId: 1 }, frameId: 0, origin: OTHER })
    t.activated({ tabId: 5, windowId: 1 })
    t.removed(6)
    expect(t.here).toBe(SITE)
    t.removed(5)
    expect([t.active, t.here]).toEqual([null, null])
    // a tab reopened with the same id is asked again
    expect(t.activated({ tabId: 6, windowId: 1 })).toBe(true)
  })
})

describe('in the side panel', () => {
  it('asks its window’s tabs where they are on its start, and shows the active one’s site', async () => {
    const p = fakePanel({ tabs: [{ id: 5 }, { id: 6, active: true }, { id: 7 }], sites: { 5: OTHER, 6: SITE } })
    const seen: (string | null)[] = []
    const unwatch = watchActiveSite(() => seen.push(activeSite()))
    const stop = await startSiteHere()
    await vi.waitFor(() => expect(activeSite()).toBe(SITE))
    // every tab asked; tab 7 has no content script (opened before the extension was installed)
    expect(p.asked.sort()).toEqual([5, 6, 7])
    expect(seen).toEqual([SITE])
    stop()
    unwatch()
    expect(activeSite()).toBeNull()
    expect(p.listeners()).toBe(0)
  })

  it('follows a tab switch, a page that loads elsewhere, a closed tab, and its own window only', async () => {
    const p = fakePanel({ tabs: [{ id: 5, active: true }, { id: 6 }], sites: { 5: SITE, 6: OTHER } })
    const stop = await startSiteHere()
    await vi.waitFor(() => expect(activeSite()).toBe(SITE))
    p.onActivated.fire({ tabId: 6, windowId: 1 })
    expect(activeSite()).toBe(OTHER)
    // another window's switch and its pages are that window's panel's
    p.onActivated.fire({ tabId: 5, windowId: 2 })
    p.onUpdated.fire(6, { status: 'loading' }, { id: 6, windowId: 2 })
    p.say(6, 2, 0, 'https://elsewhere.example')
    expect(activeSite()).toBe(OTHER)
    // the active tab goes to another site: nothing while it loads, then its new page
    p.sites[6] = 'https://next.example'
    p.onUpdated.fire(6, { status: 'loading' }, { id: 6, windowId: 1 })
    expect(activeSite()).toBeNull()
    p.onUpdated.fire(6, { status: 'complete' }, { id: 6, windowId: 1 })
    await vi.waitFor(() => expect(activeSite()).toBe('https://next.example'))
    // back to the first tab, then it closes
    p.onActivated.fire({ tabId: 5, windowId: 1 })
    expect(activeSite()).toBe(SITE)
    p.onRemoved.fire(5, { windowId: 1, isWindowClosing: false })
    expect(activeSite()).toBeNull()
    stop()
  })

  it('takes the site from the sender alone: what the message says of itself counts for nothing', async () => {
    const p = fakePanel({ tabs: [{ id: 5, active: true }], sites: {} })
    const stop = await startSiteHere()
    await vi.waitFor(() => expect(p.asked).toEqual([5]))
    p.say(5, 1, 0, SITE, { origin: OTHER, url: `${OTHER}/`, tab: { id: 5, windowId: 1 } })
    expect(activeSite()).toBe(SITE)
    // a frame inside the page can't speak for it, even with the page's own origin
    p.say(5, 1, 3, OTHER)
    expect(activeSite()).toBe(SITE)
    // another message type is no "here"
    p.onMessage.fire({ type: 'winterlock:dapp', method: 'eth_chainId' }, { tab: { id: 5, windowId: 1 }, frameId: 0, origin: OTHER }, () => {})
    expect(activeSite()).toBe(SITE)
    stop()
  })

  it('does nothing outside the side panel: in an extension tab, or in the web app', async () => {
    const p = fakePanel({ tabs: [{ id: 5, active: true }], sites: { 5: SITE }, inTab: true })
    const stop = await startSiteHere()
    expect([p.listeners(), p.asked, activeSite()]).toEqual([0, [], null])
    stop()
    delete (globalThis as any).chrome
    ;(globalThis as any).location = { protocol: 'https:', hash: '' }
    const none = await startSiteHere()
    expect(activeSite()).toBeNull()
    none()
  })
})

describe('where the site bar stands while the two are compared (Q33)', () => {
  it('on top unless the play page’s setting says at the foot', async () => {
    const { db } = await freshDb()
    expect(await barPlace(db)).toBe('top')
    await putSetting(db, BAR_PLACE_KEY, 'foot')
    expect(await barPlace(db)).toBe('foot')
    await putSetting(db, BAR_PLACE_KEY, 'side')
    expect(await barPlace(db)).toBe('top')
    expect(BAR_PLACE_KEY).toBe('site:barPlace')
  })
})

describe('the content script (extension/content.js)', () => {
  /** content.js in a page whose tab is visible or not; what it sends the extension. */
  function page(visible: boolean) {
    const sent: unknown[] = []
    const on: Record<string, Listener[]> = {}
    const onMessage = event()
    const doc = { visibilityState: visible ? 'visible' : 'hidden', addEventListener: (t: string, f: Listener) => (on[`document:${t}`] ??= []).push(f) }
    const win = { addEventListener: (t: string, f: Listener) => (on[`window:${t}`] ??= []).push(f), postMessage: () => {} }
    const api = { runtime: { sendMessage: async (m: unknown) => void sent.push(m), onMessage } }
    const code = readFileSync(new URL('../extension/content.js', import.meta.url), 'utf8')
    new Function('globalThis', 'chrome', 'window', 'document', 'location', 'addEventListener', code)({}, api, win, doc, { origin: SITE }, win.addEventListener)
    const fire = (k: string, ev: object = {}) => (on[k] ?? []).forEach((f) => f(ev))
    return { sent, doc, fire, onMessage }
  }

  it('says nothing as its page loads, is shown again or its tab is switched to, so no page view wakes the extension; it says “here” when the panel asks, from a hidden tab too, a message that holds nothing but its type', () => {
    const p = page(true)
    p.fire('window:pageshow', { type: 'pageshow', isTrusted: true, persisted: false })
    p.doc.visibilityState = 'hidden'
    p.fire('document:visibilitychange', { type: 'visibilitychange', isTrusted: true })
    p.doc.visibilityState = 'visible'
    p.fire('document:visibilitychange', { type: 'visibilitychange', isTrusted: true })
    expect(p.sent).toEqual([])
    p.onMessage.fire({ type: WHERE }, {}, () => {})
    expect(p.sent).toEqual([{ type: HERE }])
    const hidden = page(false)
    expect(hidden.sent).toEqual([])
    hidden.onMessage.fire({ type: WHERE }, {}, () => {})
    expect(hidden.sent).toEqual([{ type: HERE }])
  })

  it('a page the browser shows again without loading it (back or forward from its cache, a prerendered page shown) says “here” itself, on the browser’s own event only', () => {
    const p = page(true)
    p.fire('window:pageshow', { type: 'pageshow', isTrusted: true, persisted: true })
    p.fire('document:prerenderingchange', { type: 'prerenderingchange', isTrusted: true })
    expect(p.sent).toEqual([{ type: HERE }, { type: HERE }])
    // the same events, dispatched by the page: nothing
    p.fire('window:pageshow', { type: 'pageshow', isTrusted: false, persisted: true })
    p.fire('document:prerenderingchange', { type: 'prerenderingchange', isTrusted: false })
    expect(p.sent).toHaveLength(2)
  })
})

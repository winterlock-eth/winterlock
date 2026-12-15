import { ext, inPanel } from './extension'

/** A page's request, from the content script. */
export const DAPP = 'winterlock:dapp'
/** The panel's word to the content scripts: the sites, accounts or chain changed, or the panel opened. */
export const CHANGED = 'winterlock:dapp-changed'
/** Tells the extension's content scripts to ask again for their accounts and chain. */
export function broadcast() {
  const c = ext()
  if (!c?.tabs?.query) return
  c.tabs.query({}).then(
    (tabs: { id?: number }[]) => {
      for (const t of tabs) if (t.id !== undefined) c.tabs.sendMessage(t.id, { type: CHANGED }).catch(() => {})
    },
    () => {},
  )
}

/** The site of a request: the browser's own word for the sending frame's origin. */
export function siteOf(sender: { origin?: string; url?: string }): string | null {
  let o = sender.origin
  if (!o && sender.url) {
    try {
      o = new URL(sender.url).origin
    } catch {
      return null
    }
  }
  return o && o !== 'null' ? o : null
}

export interface DappListener {
  answer(origin: string, tab: number, method: string, params: unknown): Promise<unknown>
  error(e: unknown): { code: number; message: string; data?: unknown }
  dropTab(tab: number, why: string): void
  close(): void
}

/** Listen only in the sending window's side panel, for the browser's top frame. */
export async function listenDapps(listener: DappListener): Promise<() => void> {
  const c = ext()
  if (!c?.runtime?.onMessage || !c.windows?.getCurrent || !(await inPanel())) return () => {}
  const windowId: number = (await c.windows.getCurrent()).id
  const onMessage = (m: any, sender: any, reply: (r: unknown) => void) => {
    if (m?.type !== DAPP || typeof m.method !== 'string') return
    const tab = sender?.tab
    // another window's tab is that window's panel's to answer; a frame inside the page isn't the site
    if (!tab || !Number.isInteger(tab.id) || tab.windowId !== windowId || sender.frameId !== 0) return
    const origin = siteOf(sender)
    if (!origin) {
      reply({ error: { code: 4100, message: 'a page without an origin' } })
      return
    }
    listener.answer(origin, tab.id, m.method, m.params).then(
      (result) => reply({ result: result === undefined ? null : result }),
      (e) => reply({ error: listener.error(e) }),
    )
    return true
  }
  const onRemoved = (tabId: number) => listener.dropTab(tabId, 'the page was closed')
  const onUpdated = (tabId: number, info: { status?: string }) => {
    if (info?.status === 'loading') listener.dropTab(tabId, 'the page was left')
  }
  c.runtime.onMessage.addListener(onMessage)
  c.tabs?.onRemoved?.addListener(onRemoved)
  c.tabs?.onUpdated?.addListener(onUpdated)
  // the pages that asked while the panel was closed are waiting for it
  broadcast()
  return () => {
    c.runtime.onMessage.removeListener(onMessage)
    c.tabs?.onRemoved?.removeListener(onRemoved)
    c.tabs?.onUpdated?.removeListener(onUpdated)
    listener.close()
  }
}

// The extension's content script: carries the page's requests from Winterlock's provider (inpage.js,
// in the page's world) to the side panel, and the answers back. The panel answers only its own
// window's tabs (src/lib/dapp-ext.ts). With no panel open, nobody answers: then this script says
// the chain and "no accounts" itself, and for anything else asks the extension to open the panel,
// waits until the panel says it is there, and asks again. The site is the browser's word for this
// frame's origin: the panel reads it from the message's sender, not from here.
// For the panel's site bar (src/lib/site-here.ts) it also says "here" while its page is shown (at
// its start, on pageshow, when its tab becomes visible) and whenever the panel asks: a message
// that carries nothing, as the panel takes the site from its sender.
;(() => {
  // Firefox's `browser` answers with promises; Chromium's `chrome` does too in Manifest V3
  const api = globalThis.browser?.runtime ? globalThis.browser : chrome
  const DAPP = 'winterlock:dapp'
  const CHANGED = 'winterlock:dapp-changed'
  const OPEN = 'winterlock:open-panel'
  const TO_CONTENT = 'winterlock:to-content'
  const TO_PAGE = 'winterlock:to-page'
  const HERE = 'winterlock:here'
  const WHERE = 'winterlock:where'
  const CLOSED = { code: 4900, message: 'Winterlock isn’t open: open it with Winterlock’s button in the toolbar, then try again.' }
  let chainId = '__WINTERLOCK_CHAIN__'
  let wake = []

  const post = (m) => window.postMessage({ target: TO_PAGE, ...m }, location.origin)

  /** The panel's answer, or null if no panel answered (none open in this window, or the extension reloaded). */
  async function ask(method, params) {
    try {
      const r = await api.runtime.sendMessage({ type: DAPP, method, params })
      return r && typeof r === 'object' && ('result' in r || 'error' in r) ? r : null
    } catch {
      return null
    }
  }

  /** Waits until the panel says it is there, at most `ms`. */
  const panelReady = (ms) =>
    new Promise((ok) => {
      wake.push(ok)
      setTimeout(ok, ms)
    })

  async function handle(method, params) {
    let r = await ask(method, params)
    if (r === null) {
      if (method === 'eth_chainId') return { result: chainId }
      if (method === 'net_version') return { result: String(Number.parseInt(chainId, 16)) }
      if (method === 'eth_accounts') return { result: [] }
      let opened = null
      try {
        opened = await api.runtime.sendMessage({ type: OPEN })
      } catch {
        /* below */
      }
      if (opened?.opened) {
        await panelReady(20_000)
        r = await ask(method, params)
      }
      if (r === null) return { error: CLOSED }
    }
    if (method === 'eth_chainId' && typeof r.result === 'string') chainId = r.result
    return r
  }

  window.addEventListener('message', async (ev) => {
    if (ev.source !== window || ev.data?.target !== TO_CONTENT) return
    const { id, method, params } = ev.data
    if (typeof id !== 'number' || typeof method !== 'string') return
    post({ id, ...(await handle(method, params)) })
  })

  // the panel's site bar: this page says it is here while it is shown, and when the panel asks;
  // with no panel open, no one answers
  const here = () => {
    try {
      Promise.resolve(api.runtime.sendMessage({ type: HERE })).catch(() => {})
    } catch {
      /* the extension reloaded: this script is left over */
    }
  }
  const shown = () => {
    if (document.visibilityState === 'visible') here()
  }
  shown()
  window.addEventListener('pageshow', shown)
  document.addEventListener('visibilitychange', shown)

  // the panel opened, or a site, account or chain changed: the provider learns what it is now
  api.runtime.onMessage.addListener((m) => {
    if (m?.type === WHERE) {
      here()
      return
    }
    if (m?.type !== CHANGED) return
    for (const f of wake.splice(0)) f()
    ;(async () => {
      const [a, c] = await Promise.all([ask('eth_accounts'), ask('eth_chainId')])
      if (a === null || c === null) return
      chainId = c.result ?? chainId
      post({ event: 'state', accounts: a.result ?? [], chainId })
    })()
  })
})()

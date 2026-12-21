// The extension's content script: carries the page's requests from Winterlock's provider (inpage.js,
// in the page's world) to the side panel, and the answers back. The panel answers only its own
// window's tabs (src/lib/dapp-ext.ts). With no panel open, nobody answers: then this script says
// the chain and "no accounts" itself, and for anything else asks the extension to open the panel,
// waits until the panel says it is there, and asks again. The site is the browser's word for this
// frame's origin: the panel reads it from the message's sender, not from here.
// For the panel's site bar (src/lib/site-here.ts) it also says "here" when the panel asks: a
// message that carries nothing, as the panel takes the site from its sender. It says it by itself
// only when the browser shows its page again without loading it (below), so a page that loads or
// a tab switch wakes no part of the extension while no panel is open.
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
  // the panel had the transaction and closed: it may be signed and sent, so never asked again by itself
  const LOST = { code: -32000, message: 'Winterlock closed before it answered. The transaction may have been signed and sent. Check it in Winterlock before sending it again.' }
  const SENDS = ['eth_sendTransaction', 'wallet_sendCalls']
  let chainId = '__WINTERLOCK_CHAIN__'
  let wake = []

  const post = (m) => window.postMessage({ target: TO_PAGE, ...m }, location.origin)

  /** The panel's answer, or null if no panel answered (none open in this window, or the extension
   * reloaded). For a transaction, LOST where a panel took the request and closed before its answer. */
  async function ask(method, params) {
    let sent
    try {
      sent = api.runtime.sendMessage({ type: DAPP, method, params })
    } catch {
      return null
    }
    try {
      const r = await sent
      return r && typeof r === 'object' && ('result' in r || 'error' in r) ? r : null
    } catch (e) {
      return SENDS.includes(method) && !/Receiving end does not exist/.test(e?.message) ? { error: LOST } : null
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

  // the panel's site bar: this page says it is here when the panel asks (as it opens, for a tab
  // activated it hasn't heard from, and for a page once it has loaded). A page back from the
  // browser's back-forward cache, or a prerendered one now shown, may load nothing the panel hears
  // of, so it says so itself; only on the browser's own event, never on one a page dispatches
  const here = () => {
    try {
      Promise.resolve(api.runtime.sendMessage({ type: HERE })).catch(() => {})
    } catch {
      /* the extension reloaded: this script is left over */
    }
  }
  const shownAgain = (ev) => {
    if (ev.isTrusted && (ev.persisted || ev.type === 'prerenderingchange')) here()
  }
  window.addEventListener('pageshow', shownAgain)
  document.addEventListener('prerenderingchange', shownAgain)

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

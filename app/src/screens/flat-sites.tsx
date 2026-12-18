import { useEffect, useRef, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { listenDapps } from '../lib/dapp-port'
import { inPanel } from '../lib/extension'
import { activeSite, activeTabId, startSiteHere, watchActiveSite } from '../lib/site-here'
import { type FlatAsk, flatDapps } from '../lib/flat-dapps'
import { type FlatAccount, connectFlat } from '../lib/flat-owner'
import { Addr, ErrorLine, HoldButton, Panel, Progress, useAction } from '../ui'
import { SiteTxReview } from './flat-site-review'

/** The page connected in the active tab, with its own Disconnect, for the site bar. */
export type FlatConnection = { origin: string; disconnect: () => void }

export type FlatSiteState = { ask?: FlatAsk; offline: boolean; connection?: FlatConnection }

/** The site listener of an open wallet. Only the extension's panel has a port to a site. Never
 * accept a site identity from a pasted request or a window.postMessage event. The listener lasts
 * while the same Safe and device registration stay open: a new balance or nonce keeps the pages
 * connected. `settled`: a site's transaction was paid or is pending in the wallet. */
export function useFlatSites(wallet: FlatAccount | undefined, settled?: () => void): FlatSiteState {
  const { env } = useWallet()
  const [ask, setAsk] = useState<FlatAsk>()
  const [connection, setConnection] = useState<FlatConnection>()
  const [offline, setOffline] = useState(false)
  const latest = useRef({ wallet, settled })
  latest.current = { wallet, settled }
  const identity = wallet && `${wallet.safe} ${wallet.owner} ${wallet.registration} ${wallet.cosigner ?? ''}`
  useEffect(() => {
    const open = latest.current.wallet
    setAsk(undefined)
    setConnection(undefined)
    setOffline(false)
    if (!open) return
    let stop: (() => void) | undefined
    let gone = false
    async function start(wallet: FlatAccount) {
      if (!(await inPanel()) || gone) return
      const local = await connectFlat()
      if (gone) return
      // A grant belongs to one open tab. A second tab at the same origin
      // must not inherit the bar or the first tab's permission.
      const refresh = () => {
        if (gone) return
        const tab = activeTabId()
        const origin = activeSite()
        setConnection(tab !== null && origin && listener.connected(tab, origin)
          ? { origin, disconnect: () => listener.disconnect(tab, origin) }
          : undefined)
      }
      const listener = flatDapps(env, local, wallet, request => {
        if (!gone) setAsk(request)
      }, () => {
        if (!gone) latest.current.settled?.()
      }, refresh)
      const close = await listenDapps(listener)
      if (gone) return close()
      stop = close
      const endTabs = await startSiteHere().catch(() => undefined)
      if (gone) return endTabs?.()
      const unwatch = watchActiveSite(refresh)
      stop = () => { unwatch(); endTabs?.(); close() }
      refresh()
    }
    start(open).catch(() => { if (!gone) setOffline(true) })
    return () => {
      gone = true
      stop?.()
    }
  }, [env, identity])
  return { ask, offline, connection }
}

/** The site bar: the page connected in the active tab, and its Disconnect; nothing while none is. */
export function FlatSiteBar({ connection }: Pick<FlatSiteState, 'connection'>) {
  if (!connection) return null
  return (
    <section class="site-bar stratum--night stratum--grain" aria-label="Connected site" data-testid="site-bar" data-origin={connection.origin}>
      <div class="site-bar__row">
        <p class="site-bar__site">
          <span class="site-bar__host" title={connection.origin}>
            <span class="site-bar__domain" data-testid="site-bar-host">{new URL(connection.origin).host}</span>
          </span>
          <span class="site-bar__mark" aria-hidden="true" />
          <span class="sr-only">Connected</span>
        </p>
        <button type="button" class="btn btn--secondary" data-testid="site-bar-disconnect" onClick={connection.disconnect}>
          Disconnect
        </button>
      </div>
    </section>
  )
}

/** The request a site is waiting on, for review in the panel; nothing when there is none. A new
 * request scrolls into view: the member asked for it on the page beside the panel. */
export function FlatSiteAsk({ ask, offline, wallet }: FlatSiteState & { wallet: FlatAccount }) {
  const act = useAction()
  const at = useRef<HTMLDivElement>(null)
  const stage = ask && `${ask.id} ${ask.tx === 'checking' ? 'checking' : ask.refused ? 'refused' : 'review'}`
  useEffect(() => { if (stage) at.current?.scrollIntoView({ block: 'start' }) }, [stage])
  if (offline) return <p class="error">Could not connect the local wallet to this panel. Reopen it to try again.</p>
  if (!ask) return <ErrorLine error={act.error} />
  const { message, tx } = ask
  if (ask.refused) return (
    <div ref={at}><Panel title="Transaction refused" tone="warn" testid="flat-site-refused">
      <p class="sign-msg__origin" data-testid="flat-origin">{ask.origin}</p>
      <p data-testid="flat-site-refusal">{ask.refused}</p>
      <p class="t-small">Nothing was signed. The site was told why.</p>
      <button type="button" class="btn btn--secondary" onClick={ask.reject} data-testid="flat-site-dismiss">Dismiss</button>
    </Panel></div>
  )
  const title = tx ? (tx !== 'checking' && tx.review.intent.kind === 'erc20' ? 'Review a token payment' : 'Review a transaction')
    : message ? 'Review a signature' : 'Connect a site'
  return (
    <div ref={at}><Panel title={title} testid="flat-site">
      <p class="sign-msg__origin" data-testid="flat-origin">{ask.origin}</p>
      <p>Local chain {ask.chain}</p>
      <Addr value={wallet.safe} full label="Safe" />
      {tx === 'checking' ? <p data-testid="flat-site-checking">Checking the transaction, the Safe and the fee…</p>
        : tx ? <SiteTxReview origin={ask.origin} chain={ask.chain} tx={tx} />
          : message ? <>
            <p>{message.method}</p>
            <pre class="sign-msg__body" data-testid="flat-site-message">{message.body}</pre>
            <Addr value={message.hash} label="Message hash" />
            {message.permit && <p class="error">This permit may allow someone to spend your tokens.</p>}
            <p>Anyone with this signature can check it against the Safe. Only approve a message you understand.</p>
          </> : <p>This page will see your Safe address and can ask to sign messages and send transactions until you leave the page or close this wallet.</p>}
      <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={ask.reject} data-testid="flat-site-reject">Reject</button>
      {tx !== 'checking' && <HoldButton key={ask.id} disabled={act.busy} testid="flat-site-approve"
        label={tx ? 'Hold to sign and send' : message ? 'Hold to sign' : 'Hold to connect'} onDone={() => void act.run(ask.approve)} />}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Panel></div>
  )
}

/** The listener, the connected site's bar and its requests in one place, for screens that show
 * them where they are. */
export function FlatSites({ wallet, settled }: { wallet: FlatAccount; settled?: () => void }) {
  const sites = useFlatSites(wallet, settled)
  return (
    <>
      <FlatSiteBar connection={sites.connection} />
      <FlatSiteAsk {...sites} wallet={wallet} />
    </>
  )
}

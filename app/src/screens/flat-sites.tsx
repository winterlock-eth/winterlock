import { useEffect, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { listenDapps } from '../lib/dapp-port'
import { inPanel } from '../lib/extension'
import { type FlatAsk, flatDapps } from '../lib/flat-dapps'
import { type FlatAccount, connectFlat } from '../lib/flat-owner'
import { Addr, ErrorLine, HoldButton, Panel, Progress, useAction } from '../ui'

/** Only the extension's panel has a port to a site. Never accept a site
 * identity from a pasted request or a window.postMessage event. */
export function FlatSites({ wallet }: { wallet: FlatAccount }) {
  const { env } = useWallet()
  const [ask, setAsk] = useState<FlatAsk>()
  const act = useAction()
  const [offline, setOffline] = useState(false)
  useEffect(() => {
    let stop: (() => void) | undefined
    let gone = false
    async function open() {
      if (!(await inPanel()) || gone) return
      const local = await connectFlat()
      if (gone) return
      const listener = flatDapps(env, local, wallet, request => {
        if (!gone) setAsk(request)
      })
      const close = await listenDapps(listener)
      if (gone) close()
      else stop = close
    }
    open().catch(() => { if (!gone) setOffline(true) })
    return () => {
      gone = true
      stop?.()
    }
  }, [env, wallet])

  if (offline) return <p class="error">Could not connect the local wallet to this panel. Reopen it to try again.</p>
  if (!ask) return <ErrorLine error={act.error} />
  const { message } = ask
  return (
    <Panel title={message ? 'Review a signature' : 'Connect a site'} testid="flat-site">
      <p class="sign-msg__origin" data-testid="flat-origin">{ask.origin}</p>
      <p>Local chain {ask.chain}</p>
      <Addr value={wallet.safe} full label="Safe" />
      {message ? <>
        <p>{message.method}</p>
        <pre class="sign-msg__body" data-testid="flat-site-message">{message.body}</pre>
        <Addr value={message.hash} label="Message hash" />
        {message.permit && <p class="error">This permit may allow someone to spend your tokens.</p>}
        <p>Anyone with this signature can check it against the Safe. Only approve a message you understand.</p>
      </> : <p>This page will see your Safe address and can ask to sign messages until you leave the page or close this wallet.</p>}
      <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={ask.reject} data-testid="flat-site-reject">Reject</button>
      <HoldButton key={ask.id} disabled={act.busy} testid="flat-site-approve"
        label={message ? 'Hold to sign' : 'Hold to connect'} onDone={() => void act.run(ask.approve)} />
      <Progress step={act.step} started={act.started} />
    </Panel>
  )
}

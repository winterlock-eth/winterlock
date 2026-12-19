// The flat wallet's sites (lib/flat-dapps.ts) in the release's design: the site bar on Home
// (screens/site-bar.tsx, SiteBarView), and a site's request as the release's request screen shows
// it (screens/dapp-ask.tsx): the site as the bar's row shows it (SiteHead), then the bar's steps to
// connect (FlowPanel), a transaction's review (flat-site-review.tsx) or a message to sign, under the
// guard against a press meant for what was there before (AskGuard); a refused transaction as the
// release's refused bar says one (screens/dapp-refused.tsx, RefusedNote). On each screen the request
// opens over it from the screen bar's row, as the account menu does (useFlatSiteAsk, BarSheet; Max,
// 19 Dec). Connected sites, from the bar's menu, in the release's list's rows and words
// (dapp-ask.tsx, ConnectedSites). The wallet's own checks, signing and payment stay underneath
// (flatDapps, flatMessage, flatPayment).
import { useContext, useEffect, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, isAddressEqual } from 'viem'
import { AppContext, type AppState } from '../app'
import { useWallet } from '../wallet-context'
import { short } from '../lib/chain'
import type { Ask } from '../lib/dapp-ext'
import { listenDapps } from '../lib/dapp-port'
import { inPanel } from '../lib/extension'
import { noteTokens } from '../lib/held-tokens'
import { activeSite, activeTabId, startSiteHere, watchActiveSite } from '../lib/site-here'
import { type EstimateState } from '../lib/balance-changes'
import { type FlatAsk, flatDapps } from '../lib/flat-dapps'
import { type FlatAccount, connectFlat } from '../lib/flat-owner'
import { STILL_PENDING } from '../lib/flat-relay'
import { loadSuffixes, suffixesNow } from '../lib/site-name'
import { AddrPic, BarSheet, ErrorLine, HoldButton, NetworkMark, Panel, Progress, ShortAddr, type StepState } from '../ui'
import { PermitFacts, usePermitReads } from './approvals'
import { signLabel } from './balance-changes'
import { AskGuard, TEXTS as ASK } from './dapp-ask'
import { RefusedNote, TEXTS as REFUSED } from './dapp-refused'
import { MessageButtons, MessageNotes, RefusedMessage, TEXTS as GUARD_TEXTS } from './message-guards'
import { TypedMessage } from './typed-message'
import { type BarActions, type BarChoice, type Flow, type Open, type Step, FlowPanel, SiteBarView, SiteHead, askIcon, barAccount, barSite, focusStep, hostOf, ownAccount, stepAfter, stepBefore, useHostFit } from './site-bar'
import { FlatReader, SiteTxReview, TEXTS as REVIEW, flatShownName } from './flat-site-review'

/** The page connected in the active tab, with its own Disconnect, for the site bar: the wallet's
 * Safe it sees, on the wallet's chain, and the wallet's owner, which names it. */
export type FlatConnection = { origin: string; chain: number; safe: Address; owner: Address; disconnect: () => void }

export type FlatSiteState = { ask?: FlatAsk; offline: boolean; connection?: FlatConnection }

/** The site listener of an open wallet. Only the extension's panel has a port to a site. Never
 * accept a site identity from a pasted request or a window.postMessage event. The listener lasts
 * while the same Safe and device registration stay open: a new balance or nonce keeps the pages
 * connected. `settled`: a site's transaction was paid or is pending in the wallet. `connected`:
 * every site connected, in any tab, for Connected sites: one each, in the order they connected,
 * its Disconnect ending it in each of its tabs. */
export function useFlatSites(wallet: FlatAccount | undefined, settled?: () => void): FlatSiteState & { connected: FlatConnection[] } {
  const { env } = useWallet()
  const [ask, setAsk] = useState<FlatAsk>()
  const [connection, setConnection] = useState<FlatConnection>()
  const [connected, setConnected] = useState<FlatConnection[]>([])
  const [offline, setOffline] = useState(false)
  const latest = useRef({ wallet, settled })
  latest.current = { wallet, settled }
  const identity = wallet && `${wallet.safe} ${wallet.owner} ${wallet.registration} ${wallet.cosigner ?? ''}`
  useEffect(() => {
    const open = latest.current.wallet
    setAsk(undefined)
    setConnection(undefined)
    setConnected([])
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
        const seen = { chain: local.chain, safe: wallet.safe, owner: wallet.owner }
        setConnection(tab !== null && origin && listener.connected(tab, origin)
          ? { origin, ...seen, disconnect: () => listener.disconnect(tab, origin) }
          : undefined)
        const tabs = new Map<string, number[]>()
        for (const c of listener.connections()) tabs.set(c.origin, [...(tabs.get(c.origin) ?? []), c.tab])
        setConnected([...tabs].map(([origin, ids]) => ({ origin, ...seen, disconnect: () => ids.forEach(t => listener.disconnect(t, origin)) })))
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
  return { ask, offline, connection, connected }
}

/** Nothing to do: the flat wallet's bar has no Connect and one account (BarActions). */
const NONE = () => {}

/** The site bar (screens/site-bar.tsx, SiteBarView): the page connected in the active tab, its icon
 * and host, the mark, Details, which shows the account it sees on the wallet's network, and
 * Disconnect; nothing while none is connected. The flat wallet connects a page on its own request
 * only, so the bar has no Connect, and its one account no choice of another. Escape, or a tap
 * outside the bar, closes Details. */
export function FlatSiteBar({ connection }: Pick<FlatSiteState, 'connection'>) {
  const [open, setOpen] = useState<Open>(null)
  const [suffixes, setSuffixes] = useState(suffixesNow)
  const [broken, setBroken] = useState<string | null>(null)
  const origin = connection?.origin ?? null
  useEffect(() => { loadSuffixes().then(setSuffixes, () => {}) }, [])
  useEffect(() => setOpen(null), [origin])
  useEffect(() => {
    if (open === null) return
    const key = (e: KeyboardEvent) => { if (e.key === 'Escape') setOpen(null) }
    const outside = (e: PointerEvent) => {
      if (!(e.target instanceof Element) || !e.target.closest('[data-testid="site-bar"]')) setOpen(null)
    }
    addEventListener('keydown', key)
    addEventListener('pointerdown', outside)
    return () => {
      removeEventListener('keydown', key)
      removeEventListener('pointerdown', outside)
    }
  }, [open])
  const fit = useHostFit(() => document.querySelector<HTMLElement>('[data-testid="site-bar"] [data-testid="site-bar-host"]'), origin, suffixes)
  if (!connection) return null
  const { chain, safe, owner } = connection
  // the wallet's Safe is the member's own wallet, whose owner the bar names it by
  const account = { ...ownAccount(barAccount({ chain, safe }, owner, undefined), { safe, wallet: true }), network: flatShownName(chain) }
  const icon = askIcon(connection.origin)
  const on: BarActions = {
    toggle: () => setOpen(o => (o === null ? 'details' : null)),
    disconnect: connection.disconnect,
    connect: NONE, pick: NONE, pickChain: NONE, next: NONE, back: NONE, grant: NONE,
    iconFailed: () => setBroken(icon),
  }
  return <SiteBarView site={barSite(connection.origin, account, suffixes)} icon={icon && icon !== broken ? icon : null} open={open} flow={null} owner={owner} on={on} fit={fit} />
}

/** Connected sites, from the bar's menu: each site connected to the wallet, in the release's rows
 * and words (dapp-ask.tsx, ConnectedSites), with its Disconnect, which ends the connection and tells
 * the site; "None yet" while none is. A site sees the wallet's own Safe alone: from another Safe's
 * home (`here`) its address follows, and there is no "Use this Safe". */
export function FlatConnectedSites({ connected, here }: { connected: FlatConnection[]; here: { chain: number; safe: Address } }) {
  return (
    <Panel>
      {connected.length === 0 ? (
        <p class="t-muted t-small" data-testid="dapp-sites-none">None yet</p>
      ) : (
        connected.map((c) => (
          <p key={c.origin} class="t-small row" data-testid="dapp-site" data-origin={c.origin}>
            <span>
              <strong>{c.origin}</strong> sees {ASK.wallet}{!(c.chain === here.chain && isAddressEqual(c.safe, here.safe)) && <> <ShortAddr value={c.safe} /></>}
            </span>{' '}
            <button type="button" class="btn btn--secondary" data-testid="dapp-disconnect" onClick={c.disconnect}>
              Disconnect
            </button>
          </p>
        ))
      )}
    </Panel>
  )
}

/** A site's own request to connect, in the site bar's steps (FlowPanel) in a ruled panel, its
 * groups apart, as the release's request shows them (dapp-ask.tsx, SiteConnectAsk): the wallet, its
 * one account as its row, with no radio, under "Choose a wallet" as the release's says it; the
 * network step skipped, as the wallet is on one; then what the site gets and Connect. Cancel on each
 * step refuses the request. */
function FlatConnect({ ask, wallet, busy, onGrant }: { ask: FlatAsk; wallet: FlatAccount; busy: boolean; onGrant: () => void }) {
  const [step, setStep] = useState<Step>('wallet')
  const choice: BarChoice = { safe: wallet.safe, wallet: true, chains: [ask.chain] }
  const flow: Flow = { choices: [choice], pick: wallet.safe, chain: ask.chain, busy, error: null }
  // the step shown takes focus at its title, as in the bar
  useEffect(() => focusStep(), [step])
  return (
    <Panel testid="dapp-connect-steps">
      <FlowPanel step={step} flow={flow} owner={wallet.owner} asked={null} on={{
        pick: NONE, pickChain: NONE,
        next: () => setStep(s => stepAfter(s, choice)),
        back: () => setStep(s => stepBefore(s, choice)),
        grant: onGrant,
        cancel: ask.reject,
      }} />
    </Panel>
  )
}

/** What a site's request is: to connect, a transaction or a message. */
const kindOf = (ask: FlatAsk) => (ask.tx ? 'tx' : ask.message ? 'message' : 'connect')

/** Where a request stands: a new one, or its next stage, shows from its top. */
const stageOf = (ask: FlatAsk | undefined) => ask && `${ask.id} ${ask.tx === 'checking' ? 'checking' : ask.refused ? 'refused' : 'review'}`

/** A site's request's title: the request's (FlatSiteAsk), or the refused bar's note's. */
export function flatAskTitle(ask: FlatAsk): string {
  if (ask.refused) return REFUSED.title('site')
  const kind = kindOf(ask)
  return `A site ${kind === 'tx' ? 'asks for a transaction' : kind === 'message' ? 'asks for a signature' : 'asks to connect'}`
}

const OFFLINE = 'Could not connect the local wallet to this panel. Reopen it to try again.'
const MESSAGE_NOTE = <p>Anyone with this signature can check it against the Safe. Only approve a message you understand.</p>

type ReqAction = { busy: boolean; step: StepState | null; started?: number; error: string | null }
const IDLE: ReqAction = { busy: false, step: null, error: null }

/** Per-request approval state, keyed by request id so one request's error or progress never
 * bleeds into another request's sheet. An approval's error outlasts its request (`outlasting`)
 * while no newer request has arrived. */
function useAskAction(askId: number | undefined) {
  const [byId, setById] = useState<Record<number, ReqAction>>({})
  const latest = useRef<number | undefined>(undefined)
  if (askId !== undefined) latest.current = askId
  const patch = (id: number, next: Partial<ReqAction>) =>
    setById(prev => ({ ...prev, [id]: { ...(prev[id] ?? IDLE), ...next } }))
  const run = async <T,>(id: number, f: (step: (label: string, p?: { done: number; total: number }) => void) => Promise<T>): Promise<T | undefined> => {
    setById(prev => {
      const kept: Record<number, ReqAction> = {}
      for (const [k, v] of Object.entries(prev)) if (v.busy) kept[Number(k)] = v
      kept[id] = { error: null, busy: true, started: Date.now(), step: null }
      return kept
    })
    try {
      return await f((label, p) => patch(id, { step: { label, done: p?.done, total: p?.total } }))
    } catch (e) {
      // a payment still pending is shown by the wallet where pending payments show, not as an error
      patch(id, { error: short(e) === STILL_PENDING ? null : short(e) })
      return undefined
    } finally {
      patch(id, { busy: false, step: null })
    }
  }
  const current = askId !== undefined ? (byId[askId] ?? IDLE) : IDLE
  const outlasting = askId === undefined && latest.current !== undefined ? (byId[latest.current]?.error ?? null) : null
  const dismiss = () => { if (latest.current !== undefined) patch(latest.current, { error: null }) }
  return { current, outlasting, run, dismiss }
}

/** Compact Option D top bar for separate site request screens: site disc/icon + host on the left,
 * network mark + name on the right. */
function TxSiteBar({ origin, chain }: { origin: string; chain: number }) {
  const [broken, setBroken] = useState(false)
  const icon = askIcon(origin)
  const host = hostOf(origin)
  const network = flatShownName(chain)
  return (
    <div class="tx-site-bar" data-testid="dapp-origin" data-origin={origin}>
      <div class="tx-site-bar__who">
        <span class="tx-site-bar__disc" aria-hidden="true">
          {icon && !broken ? <img src={icon} alt="" onError={() => setBroken(true)} /> : (host || '?').slice(0, 1).toUpperCase()}
        </span>
        <span class="tx-site-bar__host">{host}</span>
      </div>
      <span class="tx-site-bar__net">
        <NetworkMark chain={chain} />
        <span>{network}</span>
      </span>
    </div>
  )
}

/** Option D message / signature review: no outer dusk box, smaller headline, muted meaning line,
 * message box, hash below, and a compact receipt row with Details (EIP-1271 note + permit facts). */
function FlatMessageReview({ ask, msgAsk, wallet, reads }: { ask: FlatAsk; msgAsk: Ask; wallet: FlatAccount; reads: ReturnType<typeof usePermitReads> }) {
  const w = msgAsk.want as Extract<Ask['want'], { kind: 'message' }>
  const host = hostOf(ask.origin)
  const network = flatShownName(ask.chain)
  const isSignIn = w.view.text !== undefined && /sign in/i.test(w.view.text)
  const title = w.view.typed ? `Sign request from ${host}` : isSignIn ? `Sign in to ${host}` : 'Sign a message'
  const meaning = w.view.typed
    ? 'Check the fields below before signing. No transaction is sent right now.'
    : 'Proves this wallet belongs to you. No funds move and no fee is paid.'
  const body = (open: boolean) => (
    <>
      {w.view.text !== undefined && (
        <pre class="tx-msg__body" data-testid="dapp-message">
          {w.view.text}
        </pre>
      )}
      {w.view.hex && (
        <p class="t-small" data-testid="dapp-message">
          Bytes that aren’t text: <code>{w.view.hex}</code>
        </p>
      )}
      {w.view.typed && (
        <div data-testid="dapp-message">
          <TypedMessage typed={w.view.typed} chain={ask.chain} safe={wallet.safe} wallet who="site" reads={reads} open={open} />
        </div>
      )}
    </>
  )
  if (w.check?.refused) {
    return (
      <div class="tx-review">
        <RefusedMessage
          a={msgAsk}
          account={
            <p class="t-small" data-testid="dapp-account">
              {GUARD_TEXTS.askedOf(ASK.wallet)} <ShortAddr value={wallet.safe} /> on {network}
            </p>
          }
        >
          {body(true)}
        </RefusedMessage>
      </div>
    )
  }
  return (
    <div class="tx-review" data-testid="flat-site-message">
      <div class="tx-msg">
        <h2 class="tx-msg__title">{title}</h2>
        <p class="tx-msg__meaning">{meaning}</p>
        {body(false)}
        <div class="tx-msg__hash">
          <span class="tx-msg__hash-label">Message hash</span>
          <span class="tx-msg__hash-value" data-testid="dapp-message-hash" data-value={w.hash}>{w.hash}</span>
        </div>
        <MessageNotes a={msgAsk} />
      </div>
      <div class="tx-receipt">
        <div class="tx-receipt__kv">
          <span class="tx-receipt__k">Wallet</span>
          <span class="tx-receipt__v"><AddrPic address={wallet.safe} size={16} /><span>Winterlock Wallet</span></span>
        </div>
        <details class="disclosure t-small" data-testid="dapp-signature-note">
          <summary class="disclosure__summary">Details · {w.method}</summary>
          <div class="disclosure__body t-muted stack stack--sm">
            <p>{ASK.signature('site', true)}</p>
            <p data-testid="dapp-account">{network}</p>
            {w.view.typed?.permit && <PermitFacts permit={w.view.typed.permit} reads={reads} />}
            {MESSAGE_NOTE}
          </div>
        </details>
      </div>
    </div>
  )
}

function FlatSiteBody({ ask, wallet, act, sheet }: { ask: FlatAsk; wallet: FlatAccount; act: ReturnType<typeof useAskAction>; sheet?: boolean }) {
  const { env } = useWallet()
  const read = useContext(FlatReader)
  const at = useRef<HTMLDivElement>(null)
  const moved = useRef<Address[]>([])
  const [estimate, setEstimate] = useState<EstimateState>('running')
  const [warned, setWarned] = useState(false)
  const stage = stageOf(ask)
  useEffect(() => { if (stage && !at.current?.closest('.bar-sheet')) at.current?.scrollIntoView({ block: 'start' }) }, [stage])
  const { message, tx } = ask
  const msgAsk = useMemo<Ask | null>(() => message ? {
    id: ask.id,
    origin: ask.origin,
    tabId: null,
    site: { origin: ask.origin, chain: ask.chain, safe: wallet.safe, at: 0 },
    want: {
      kind: 'message',
      method: message.method,
      hash: message.hash,
      view: message.view ?? { text: message.body },
      ...(message.check ? { check: message.check } : {}),
    },
    started: false,
    done() {},
    fail() { ask.reject() },
  } : null, [ask, message, wallet.safe])
  const permit = msgAsk?.want.kind === 'message' ? msgAsk.want.view.typed?.permit : undefined
  const permitReads = usePermitReads(ask.chain, wallet.safe, permit, read)
  if (ask.refused) return (
    <div ref={at}>
      <RefusedNote who="site" open why={['wallet', ask.refused]} onDismiss={ask.reject}
        asked={<>{REFUSED.asked(ask.origin, false, REFUSED.yourWallet, REFUSED.what('eth_sendTransaction'))} {REFUSED.nothing}</>}
        data={{ origin: ask.origin, safe: wallet.safe, method: 'eth_sendTransaction' }} />
    </div>
  )
  const req = act.current
  const kind = kindOf(ask)
  const approve = () => void act.run(ask.id, async (step) => {
    const tokens = ask.tx ? moved.current : []
    await ask.approve(step)
    if (tokens.length) await noteTokens(env.db, ask.chain, wallet.safe, tokens).catch(() => {})
  })
  const reject = (cls = 'btn btn--secondary') => (
    <button type="button" class={cls} disabled={req.busy} onClick={ask.reject} data-testid="dapp-reject">Reject</button>
  )
  const isFullScreen = (!!tx && tx !== 'checking') || !!msgAsk
  const foot = sheet
    ? `screen-foot stratum--night stratum--grain${warned ? ' screen-foot--stack' : ''}`
    : 'actions row'

  if (isFullScreen) {
    return (
      <AskGuard key={ask.id} id={ask.id} guarded>
        <div ref={at} style={{ display: 'flex', flexDirection: 'column', flex: '1 0 auto' }} data-testid="flat-site" data-kind={kind} data-origin={ask.origin}>
          <TxSiteBar origin={ask.origin} chain={ask.chain} />
          {tx && tx !== 'checking' && (
            <SiteTxReview
              origin={ask.origin}
              chain={ask.chain}
              tx={tx}
              onState={setEstimate}
              onTokens={tokens => { moved.current = tokens }}
              onWarned={setWarned}
            />
          )}
          {msgAsk && <FlatMessageReview ask={ask} msgAsk={msgAsk} wallet={wallet} reads={permitReads} />}
          <Progress step={req.step} started={req.started} />
          <ErrorLine error={req.error} />
        </div>
        {tx && tx !== 'checking' && (
          <div class={foot} data-testid="dapp-buttons">
            {warned ? (
              <>
                {reject('btn btn--primary')}
                <HoldButton key={ask.id} disabled={req.busy} tone="danger" testid="flat-site-approve" label="Hold to sign anyway" onDone={approve} />
              </>
            ) : (
              <>
                <HoldButton key={ask.id} disabled={req.busy} testid="flat-site-approve" label={signLabel('Hold to sign and send', estimate)} onDone={approve} />
                {reject()}
              </>
            )}
          </div>
        )}
        {msgAsk && <MessageButtons a={msgAsk} reads={permitReads} onSign={approve} onReject={ask.reject} disabled={req.busy} class={foot} />}
      </AskGuard>
    )
  }

  return (
    <AskGuard key={ask.id} id={ask.id} guarded>
      <div ref={at} class="panel" data-testid="flat-site" data-kind={kind} data-origin={ask.origin}>
        <h2 class="panel__title">{flatAskTitle(ask)}</h2>
        <div class="stack stack--sm" data-testid="dapp-origin" data-origin={ask.origin}>
          <SiteHead origin={ask.origin} />
        </div>
        {kind === 'connect' && <FlatConnect ask={ask} wallet={wallet} busy={req.busy} onGrant={approve} />}
        {tx === 'checking' && <>
          <p class="t-muted" data-testid="flat-site-checking">{REVIEW.checking}</p>
          <div class="actions row">{reject()}</div>
        </>}
        <Progress step={req.step} started={req.started} />
        <ErrorLine error={req.error} />
      </div>
    </AskGuard>
  )
}

/** The request a site is waiting on, for review in the panel; nothing when there is none. A new
 * request, inline, scrolls into view: the member asked for it on the page beside the panel; in a
 * sheet (useFlatSiteAsk) it is in view already. The release's request screen: its title, the site as
 * the bar shows it, then the request. Connecting takes the bar's steps and Connect; a message Sign,
 * or past a permit's warning a hold, Reject the first button then; a transaction the hold that signs
 * and sends it. A refused transaction is the refused bar's note, its reason open, as the member can
 * act on it. Outside the app's screens (the local build's Home), the request's own app state: the
 * wallet's owner, its database. `act`: the approval's, where it should outlast the request (useFlatSiteAsk). */
export function FlatSiteAsk({ ask, offline, wallet, ...props }: FlatSiteState & { wallet: FlatAccount; act?: ReturnType<typeof useAskAction>; sheet?: boolean }) {
  const mine = useAskAction(ask?.id)
  const act = props.act ?? mine
  const { env } = useWallet()
  const app = useContext(AppContext)
  const own = useMemo<AppState>(() => app ?? { env, safeAccount: { owner: wallet.owner }, reload: async () => {} }, [app, env, wallet.owner])
  if (offline) return <p class="error">{OFFLINE}</p>
  if (!ask) return <ErrorLine error={act.outlasting} />
  return (
    <AppContext.Provider value={own}>
      <FlatSiteBody key={ask.id} ask={ask} wallet={wallet} act={act} sheet={props.sheet} />
    </AppContext.Provider>
  )
}

/** A site's request as every screen of the flat wallet shows it (Screen, ui.tsx): over the screen
 * from the screen bar's row, as the account menu opens (`sheet`, for HeaderSheet; BarSheet), named
 * by its title, Escape its Cancel, Reject or Dismiss; under the row (`alerts`, for HeaderAlerts),
 * what stays once it has closed: that the panel can't reach the wallet, or why an approval failed.
 * Keyed per request so one request's error outlasts it under the bar's row without bleeding into
 * another request's sheet. Nothing before the wallet is shown (`wallet`). */
export function useFlatSiteAsk({ ask, offline }: Pick<FlatSiteState, 'ask' | 'offline'>, wallet: FlatAccount | undefined) {
  const act = useAskAction(ask?.id)
  const stage = stageOf(ask)
  const full = !!ask && !ask.refused && ((!!ask.tx && ask.tx !== 'checking') || !!ask.message)
  const sheet = wallet && ask && (
    <BarSheet label={flatAskTitle(ask)} onEscape={ask.reject} at={stage} full={full} testid="flat-site-sheet">
      <FlatSiteAsk ask={ask} offline={false} wallet={wallet} act={act} sheet />
    </BarSheet>
  )
  const line = offline ? <p class="error">{OFFLINE}</p> : act.outlasting && <ErrorLine error={act.outlasting} />
  const alerts = wallet && line && (
    <div style={{ padding: 'var(--space-4) var(--screen-side)' }}>
      {line}
      {!offline && <button type="button" class="btn btn--secondary" onClick={act.dismiss} data-testid="alert-dismiss">Dismiss</button>}
    </div>
  )
  return { sheet: sheet || null, alerts: alerts || null }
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

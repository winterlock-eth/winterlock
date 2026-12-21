import { accountName, theSafe } from '../lib/wallet-view'
// What sites ask of the member, in the extension's side panel (lib/dapp-ext.ts): connecting, a
// transaction, a message. The first waiting request is shown; the panel comes here when one
// arrives and goes back once none is left. Plus the list of connected sites, on the home. A dapp
// through WalletConnect (lib/walletconnect.ts) asks the same way; its name and URL are its own word.
// A site's own request to connect shows the site as the site bar does and the bar's steps (#261).

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { type JoinedSafe, addSafe, joinedSafes } from '../lib/safe-list'
import { ctxFor } from '../lib/chain'
import { chainById } from '../lib/chains'
import { currentSafe } from '../lib/current'
import { type Answered, type Ask, connectionChain, type Site, answerExit, asks, connectSite, disconnect, lastAnswer, leaveAnswer, moveSite, openFrom, openedFromBar, reject, sites, watchAsks, watchSites } from '../lib/dapp-ext'
import type { SafeAccount } from '../lib/db'
import { GUARD_MS, ignored, lastPointerDown } from '../lib/click-guard'
import { ext } from '../lib/extension'
import { type Call, decode, safeTx } from '../lib/safe'
import { isMade, isSoloSafe, soloSafe } from '../lib/solo'
import { AddrPic, Chevron, ErrorLine, Explorer, Panel, Screen, ScreenFoot, ShortAddr, Term, go, useAction } from '../ui'
import { PermitFacts, type PermitReads, usePermitReads } from './approvals'
import { MessageNotes, RefusedMessage, TEXTS as GUARD_TEXTS, asksOrRefused } from './message-guards'
import { TypedMessage } from './typed-message'
import { Describe, useTokens } from './safe-shared'
import { CallsAsk, TEXTS as BATCH, initial } from './batch'
import { relayedLine } from './send'
import { useSafeNames } from './switcher'
import { usePartyNames } from './activity'
import { AskListGate, ListedNote } from './warning-lists'
import { type Flow, type Step, type StepActions, FlowPanel, SiteHead, chainFor, choiceOf, firstFlow, focusStep, stepAfter, stepBefore } from './site-bar'

/** The requests waiting for the member, kept current. */
export function useAsks(): Ask[] {
  const [, setN] = useState(0)
  useEffect(() => {
    const stop = watchAsks(() => setN((n) => n + 1))
    // a request queued between the render and this subscription told no one: render once more
    setN((n) => n + 1)
    return stop
  }, [])
  return asks()
}

/** The account a request is for, in its title: "your wallet", or the Safe by the name the member
 * gave it, else "the Safe" (#145). */
function safeLabel(safe: Address, owner: Address, name?: string): string {
  return isSoloSafe(safe, owner) ? TEXTS.wallet : theSafe(name)
}

/** The texts of the bar and the connect screen that #76 changed, in one place (wl-market reads them). */
export const TEXTS = {
  /** the bar (data-testid="dapp-bar"): the first request's sender and what it asks */
  bar: (who: string, asks: string) => `${who} ${asks}`,
  barVia: ' through WalletConnect',
  barMore: (n: number) => (n === 1 ? ', and 1 more request waits' : `, and ${n} more requests wait`),
  barOpen: 'Open',
  /** the connect screen's note on what the site sees (data-testid="dapp-sees") */
  seesWallet: (who: 'site' | 'dapp', chain: string) => `The ${who} sees your wallet’s address on ${chain}.`,
  seesSafe: (who: 'site' | 'dapp', chain: string) => `The ${who} sees this Safe’s address on ${chain}.`,
  notMade: (chain: string) => `Your wallet isn’t on ${chain} yet`,
  notMadeMore: (who: 'site' | 'dapp') =>
    `The ${who} sees its address already. When the ${who} asks for a transaction, the relayer creates the wallet first, and then you sign. The ${who} can’t get a message signed until then. ${who === 'dapp' ? 'Its requests wait here while Winterlock is open in this browser. ' : ''}You can disconnect the ${who} under Connected sites, in the menu.`,
  /** the request's panel title ("From your wallet", "Sign as your wallet"), and the connected sites ("sees your wallet") */
  wallet: 'your wallet',
  /** a message's note (EIP-1271; data-testid="dapp-signature-note"): one line in view, the fold's
   * summary, and the rest in the fold (#92 point 3, #94 point 3) */
  signature: (who: 'site' | 'dapp', wallet: boolean) => (wallet ? `The ${who} gets your wallet’s signature (EIP-1271)` : `The ${who} gets this Safe’s signature (EIP-1271)`),
  /** the answer's screen (data-testid="dapp-answered"), by what the answer did (data-kind) */
  answeredTitle: { sent: 'Sent', proposed: 'Proposed', signed: 'Signed', batched: 'In the batch', rejected: 'Rejected' } as const,
  /** the last answer, folded into one line above the next request (data-testid="dapp-answered-last",
   * data-kind; #90, #92, #94): `what` is its title in lower case */
  lastLine: (from: string, what: string) => `The request before this one, from ${from}: ${what}.`,
  /** the answer's line (data-testid="dapp-done"); a sent one says relayedLine's words (send.tsx) and a
   * proposed one the batch's (batch.tsx), as the batch's screen does */
  signedAs: (it: string) => `Signed as ${it}.`,
  batched: (it: string, calls: string) => `Put in the batch for ${it}, which holds ${calls} now, not signed yet.`,
  /** a rejection's line (data-kind="rejected", #92) */
  rejected: 'Nothing was signed or sent.',
  /** what the site got (data-testid="dapp-site-got") */
  siteGot: {
    sent: (who: string) => `The ${who} got the transaction’s hash.`,
    proposed: (who: string) => `The ${who} got its SafeTx hash, not a transaction’s: until the signers confirm it, the ${who} may show it as pending or not found.`,
    signed: (who: string, it: string) => `The ${who} got ${it}’s signature.`,
    batched: (who: string) => `The ${who} gets its answer once the batch is sent.`,
    rejected: (who: string) => `The ${who} was told you rejected it.`,
  },
  /** the answer's buttons: back where the request came from, or to the request's wallet or Safe, in
   * the batch's words after it is sent (#90) */
  leaveBack: 'Back',
  leaveWallet: BATCH.toWallet,
  leaveSafe: BATCH.toSafe,
  openBatch: 'Open the batch',
  /** data-testid="call-fails". The relayer doesn't send a call that fails at the latest block: it
   * doesn't quote it, refuses its hand-in at the Safe's nonce, and holds one at a later nonce until
   * the call passes (the relayer's quote.ts, handin.ts and sender.ts). */
  fails: (wallet: boolean, why: string) =>
    `Sent now, ${wallet ? 'your wallet’s' : 'the Safe’s'} call would fail (${why}). Signed as it is, the relayer won’t send the transaction until that changes, and signing uses one of the nonce’s two one-time keys.`,
}

/** A bar under every other screen's title while a site waits (app.tsx puts it there): it names the
 * first request's site and what it asks. Opened from a screen, the panel comes back to that screen
 * once the requests are answered (lib/dapp-ext.ts, openFrom; app.tsx keeps the screen). */
export function AskBar() {
  const list = useAsks()
  if (!list.length || location.hash === '#/dapp') return null
  const a = list[0]
  return (
    <a class="screen-bar__alert" href="#/dapp" data-testid="dapp-bar" data-origin={a.origin} data-count={list.length} onClick={() => openFrom(location.hash)}>
      <span>
        {TEXTS.bar(a.via ? a.via.name : a.origin, asksOrRefused(a))}
        {a.via ? TEXTS.barVia : ''}
        {list.length > 1 ? TEXTS.barMore(list.length - 1) : ''}
      </span>
      <span class="dappbar-open">
        {TEXTS.barOpen}
        <Chevron class="screen-bar__icon" />
      </span>
    </a>
  )
}

export function DappAskScreen() {
  const app = useApp()
  const list = useAsks()
  const a = list[0]
  const dev = app.safeAccount
  // what the member's last answer did: its own screen once none waits, else above the next (#79)
  const done = lastAnswer()
  // the word goes once the panel shows another screen
  useEffect(() => () => leaveAnswer(true), [])
  if (!a && done && dev) return <AnswerScreen x={done} dev={dev} />
  if (!a || !dev)
    return (
      <Screen title="Requests from sites" back="/" testid="dapp-ask">
        <p class="t-muted">Nothing is waiting.</p>
      </Screen>
    )
  const who = a.via ? 'A dapp' : 'A site'
  const title = `${who} ${asksOrRefused(a)}`
  return (
    <Screen title={title} testid="dapp-ask">
      {/* the last answer in one line, the rest folded: the request below is the screen's (#90) */}
      {done && (
        <details class="disclosure t-small" data-testid="dapp-answered-last" data-kind={done.outcome.kind}>
          <summary class="disclosure__summary">{TEXTS.lastLine(done.via ?? done.origin, TEXTS.answeredTitle[done.outcome.kind].toLowerCase())}</summary>
          <div class="disclosure__body">
            <AnswerLine x={done} dev={dev} />
          </div>
        </details>
      )}
      {/* who asks, first: a site asking to connect as the site bar shows it, its icon and its host (#261) */}
      {a.want.kind === 'connect' && !a.via ? (
        <div class="stack stack--sm" data-testid="dapp-origin" data-origin={a.origin}>
          <SiteHead origin={a.origin} />
          {list.length > 1 && <p class="origin-row__meta">{list.length - 1} more waiting after this one.</p>}
        </div>
      ) : (
        // any other: its letter on a disc beside its name (design/components.css, "Who asks")
        <Panel>
          <div class="origin-row">
            <span class="origin-row__disc" aria-hidden="true">
              {initial(a.via ? a.via.name : a.origin)}
            </span>
            <div class="origin-row__who">
              {a.via ? (
                <>
                  <p>
                    From <strong class="origin-row__host" data-testid="dapp-origin">{a.via.name}</strong> through WalletConnect
                  </p>
                  {a.via.url && (
                    <p class="origin-row__meta">
                      <code data-testid="dapp-url">{a.via.url}</code>
                    </p>
                  )}
                  <p class="origin-row__meta" data-testid="dapp-claim">
                    Its name and address are what it says of itself: nothing checks them.
                  </p>
                </>
              ) : (
                <p>
                  From <strong class="origin-row__host" data-testid="dapp-origin">{a.origin}</strong>
                </p>
              )}
              {list.length > 1 && <p class="origin-row__meta">{list.length - 1} more waiting after this one.</p>}
            </div>
          </div>
        </Panel>
      )}
      <AskGuard key={a.id} id={a.id}>
        <AskListGate key={a.id} a={a}>
          {a.want.kind === 'connect' ? (
            a.via ? <ConnectAsk key={a.id} a={a} dev={dev} /> : <SiteConnectAsk key={a.id} a={a} dev={dev} />
          ) : a.want.kind === 'tx' ? (
            <TxAsk key={a.id} a={a} dev={dev} />
          ) : a.want.kind === 'calls' ? (
            <CallsAsk key={a.id} a={a} dev={dev} />
          ) : (
            <MessageAsk key={a.id} a={a} dev={dev} />
          )}
        </AskListGate>
      </AskGuard>
    </Screen>
  )
}

/** the buttons that work at once on a request that appeared by itself: they only say no */
const AT_ONCE = new Set(['dapp-reject', 'dapp-close'])

/** Around a request's own screen (#90). A request that appeared by itself, not opened from the bar,
 * may have come up under the member's pointer: for GUARD_MS its acting buttons are greyed and
 * ignore a press, and a press begun before it appeared is ignored (lib/click-guard.ts). Reject,
 * Close and folds work at once; hold buttons act on their own press only. Nothing new is said.
 * `guarded`: whether it appeared by itself, where the request isn't the extension's queue's (the
 * flat wallet's, screens/flat-sites.tsx, always does). */
export function AskGuard(props: { id: number; guarded?: boolean; children: ComponentChildren }) {
  const [guarded] = useState(() => props.guarded ?? !openedFromBar(props.id))
  const [shownAt] = useState(() => performance.now())
  const [on, setOn] = useState(guarded)
  useEffect(() => {
    if (!guarded) return
    const t = setTimeout(() => setOn(false), Math.max(0, GUARD_MS - (performance.now() - shownAt)))
    return () => clearTimeout(t)
  }, [])
  function onClickCapture(e: MouseEvent) {
    if (!guarded) return
    const b = (e.target as Element | null)?.closest?.('button')
    if (!b || AT_ONCE.has(b.dataset.testid ?? '')) return
    // a press from the keyboard has no pointerdown of its own (detail 0)
    if (ignored(performance.now(), shownAt, e.detail > 0 ? lastPointerDown() : null)) {
      e.preventDefault()
      e.stopPropagation()
    }
  }
  return (
    <div class="ask-guard" data-testid="dapp-guard" data-guard={on ? 'on' : 'off'} aria-disabled={on ? 'true' : undefined} onClickCapture={onClickCapture}>
      {props.children}
    </div>
  )
}

/** What the member's answer did, said once the request has left the queue (lib/dapp-ext.ts,
 * noteAnswer): a transaction sent ends as on the batch's screen, with its hash (#79). */
function AnswerLine(props: { x: Answered; dev: SafeAccount }) {
  const { x } = props
  const o = x.outcome
  const wallet = isSoloSafe(x.safe, getAddress(props.dev.owner))
  const it = wallet ? TEXTS.wallet : 'the Safe'
  const who = x.via ? 'dapp' : 'site'
  return (
    <>
      <p class="t-small" data-testid="dapp-answered-origin">
        From <strong>{x.via ?? x.origin}</strong>
      </p>
      {o.kind === 'sent' && (
        <p class={o.relay.callSuccess === false ? 'error' : 'okline'} data-testid="dapp-done" data-kind="sent" data-hash={o.hash} data-tx={o.relay.txHash ?? ''} data-status={o.relay.status}>
          {relayedLine(o.relay, wallet)} {o.relay.txHash && <Explorer base={chainById(x.chain).explorer} tx={o.relay.txHash} />}
        </p>
      )}
      {o.kind === 'proposed' && (
        <p class="okline" data-testid="dapp-done" data-kind="proposed" data-hash={o.hash}>
          {BATCH.proposed(o.nonce, o.note)}
        </p>
      )}
      {o.kind === 'signed' && (
        <p class="okline" data-testid="dapp-done" data-kind="signed">
          {TEXTS.signedAs(it)}
        </p>
      )}
      {o.kind === 'batched' && (
        <p class="okline" data-testid="dapp-done" data-kind="batched" data-calls={o.calls}>
          {TEXTS.batched(it, o.calls === 1 ? '1 call' : `${o.calls} calls`)}
        </p>
      )}
      {o.kind === 'rejected' && (
        <p data-testid="dapp-done" data-kind="rejected">
          {TEXTS.rejected}
        </p>
      )}
      <p class="t-muted t-small" data-testid="dapp-site-got">
        {o.kind === 'signed' ? TEXTS.siteGot.signed(who, it) : TEXTS.siteGot[o.kind](who)}
      </p>
    </>
  )
}

/** Once none waits: the last answer, and where to go from it (lib/dapp-ext.ts, answerExit). */
function AnswerScreen(props: { x: Answered; dev: SafeAccount }) {
  const { x } = props
  const wallet = isSoloSafe(x.safe, getAddress(props.dev.owner))
  const toSafe = answerExit(x) === `#/safe/${x.chain}/${x.safe}`
  const batched = x.outcome.kind === 'batched'
  return (
    <Screen title={TEXTS.answeredTitle[x.outcome.kind]} testid="dapp-answered" data={{ kind: x.outcome.kind }}>
      <Panel>
        <AnswerLine x={x} dev={props.dev} />
        <div class="actions row">
          {batched && (
            <button class="btn btn--primary"
              type="button"
              data-testid="dapp-open-batch"
              onClick={() => {
                leaveAnswer(true)
                go(`/safe/${x.chain}/${x.safe}/batch`)
              }}
            >
              {TEXTS.openBatch}
            </button>
          )}
          <button type="button" class={`btn ${batched ? 'btn--secondary' : 'btn--primary'}`} data-testid="dapp-leave" data-to={toSafe ? 'safe' : 'back'} onClick={() => leaveAnswer()}>
            {!toSafe ? TEXTS.leaveBack : wallet ? TEXTS.leaveWallet : TEXTS.leaveSafe}
          </button>
        </div>
      </Panel>
    </Screen>
  )
}

/** A Safe the site may be connected to: `wallet`, the member's Winterlock Wallet; `name`, the one
 * the member gave it in the switcher. */
export interface Choice {
  safe: Address
  wallet: boolean
  name?: string
}

/** A Safe to connect to, in one row (design/components.css, .addr-pic-named): its 24 px picture,
 * its name as the switcher gives it ("Winterlock Wallet" for the member's own) and its short
 * address, the address under the name where the two don't fit. The name, the short address
 * and the badge's words are what a screen reader hears as the radio's name. */
export function choiceWords(c: Choice) {
  return (
    <>
      <AddrPic address={c.safe} />
      <span class="addr-pic-named__words">
        <strong class="addr-pic-named__name">{accountName(c.wallet, c.name)}</strong>{' '}
        <span class="addr-pic-named__addr">
          <ShortAddr value={c.safe} />
        </span>
      </span>
    </>
  )
}

/** A dapp's request through WalletConnect to connect: one screen, the Safes on the network its
 * proposal names. A site's own request takes the bar's steps (SiteConnectAsk). */
function ConnectAsk(props: { a: Ask; dev: SafeAccount }) {
  const chain = connectionChain(props.a)
  const app = useApp()
  const owner = getAddress(props.dev.owner)
  const [list, setList] = useState<Choice[] | null>(null)
  const [pick, setPick] = useState<Address | null>(null)
  // whether the member's Winterlock Wallet is made on the site's chain (null: not known)
  const [ownMade, setOwnMade] = useState<boolean | null>(null)
  const act = useAction()

  useEffect(() => {
    ;(async () => {
      // the member's Safes on the chain, the Winterlock Wallet among them even before it is made
      const own = soloSafe(owner)
      ctxFor(app.env.db, chain)
        .then((ctx) => isMade(ctx, own))
        .then(setOwnMade, () => setOwnMade(null))
      const joined = await joinedSafes(app.env.db)
      const on = joined.filter((s) => s.chain === chain)
      const all: JoinedSafe[] = on.some((s) => s.solo) ? on : [{ chain, safe: own, at: 0, solo: true }, ...on]
      const choices = all.map((s): Choice => ({ safe: s.safe, wallet: isSoloSafe(s.safe, owner), name: s.name }))
      setList(choices)
      // the Safe the member has chosen (the switcher's), if the site's chain has it
      const c = await currentSafe(app.env.db, joined)
      const chosen = c && c.chain === chain ? choices.find((s) => s.safe.toLowerCase() === c.safe.toLowerCase()) : undefined
      setPick((chosen ?? choices[0]).safe)
    })()
  }, [])

  // the member's own wallet is "your wallet" (#76)
  const pickedWallet = !!pick && isSoloSafe(pick, owner)
  const sees = (pickedWallet ? TEXTS.seesWallet : TEXTS.seesSafe)(props.a.via ? 'dapp' : 'site', chainById(chain).name)
  const canAsk = props.a.via
    ? 'It can ask for transactions and signatures; each one waits here for you, while Winterlock is open in this browser. Disconnect it under Connected sites, in the menu.'
    : 'It can ask for transactions and signatures; each one waits here for you. Disconnect it under Connected sites, in the menu.'

  async function connect() {
    if (!pick) return
    await act.run(async () => {
      if (isSoloSafe(pick, owner)) await addSafe(app.env.db, chain, pick, true)
      await connectSite(app.env.db, props.a, pick)
    })
  }

  return (
    <Panel title="Connect it to">
      {list === null ? (
        <p class="t-muted">Reading your Safes…</p>
      ) : (
        <div data-testid="dapp-safes" data-count={list.length}>
          {list.length === 1 ? (
            // one choice: nothing to choose (#79), the account as a choice shows it, with no radio
            <p class="addr-pic-named" data-testid="dapp-safe" data-value={list[0].safe} data-picked={pick === list[0].safe ? 'yes' : undefined}>
              {choiceWords(list[0])}
            </p>
          ) : (
            // radio choices, as an action follows the choice (design/components.css, 4): each a whole
            // row, the radio, then the account's picture, its name and its short address
            <fieldset class="choice-group">
              <legend class="sr-only">Connect it to</legend>
              {list.map((s) => (
                <label key={s.safe} class="choice choice--account">
                  <input type="radio" name="dapp-safe" data-testid="dapp-safe" data-value={s.safe} data-picked={pick === s.safe ? 'yes' : undefined} checked={pick === s.safe} onChange={() => setPick(s.safe)} />
                  <span class="addr-pic-named">{choiceWords(s)}</span>
                </label>
              ))}
            </fieldset>
          )}
        </div>
      )}
      {pickedWallet && ownMade === false ? (
        <p class="t-small" data-testid="dapp-not-made" data-chain={chain}>
          <Term tip={TEXTS.notMadeMore(props.a.via ? 'dapp' : 'site')}>{TEXTS.notMade(chainById(chain).name)}</Term>
        </p>
      ) : (
        <p class="t-muted t-small" data-testid="dapp-sees" data-wallet={pickedWallet ? 'yes' : 'no'}>
          <Term tip={`${sees} ${canAsk}`}>What it sees and can ask</Term>
        </p>
      )}
      <ErrorLine error={act.error} />
      <ScreenFoot testid="dapp-foot">
        <button class="btn btn--primary" type="button" data-testid="dapp-connect" disabled={!pick || act.busy} onClick={connect}>
          Connect
        </button>
        <button type="button" class="btn btn--secondary" data-testid="dapp-reject" onClick={() => reject(props.a)}>
          Reject
        </button>
      </ScreenFoot>
    </Panel>
  )
}

/** A site's own request to connect (#261), in the site bar's steps and words (screens/site-bar.tsx,
 * FlowPanel): the wallet; the network, where the account is on more than one, skipped where the
 * site asked for one the account is on, shown with a word where it isn't; then what the site gets
 * and Connect. Cancel on each step refuses the request. The account first picked: the one the site
 * sees now, else the one chosen in the switcher. The grant is the request's origin, the browser's
 * word for the page that asked (lib/dapp-ext.ts, siteOf), on the network chosen (connectSite). */
function SiteConnectAsk(props: { a: Ask; dev: SafeAccount }) {
  const app = useApp()
  const { a } = props
  const owner = getAddress(props.dev.owner)
  const asked = a.want.kind === 'connect' ? (a.want.chain ?? null) : null
  const [step, setStep] = useState<Step>('wallet')
  const [flow, setFlow] = useState<Flow>({ choices: null, pick: null, chain: null, busy: false, error: null })
  const said = (e: unknown) => (e instanceof Error ? e.message : String(e))
  useEffect(() => {
    let live = true
    const db = app.env.db
    ;(async () => {
      const seen = (await sites(db)).find((s) => s.origin === a.origin)
      return firstFlow(db, owner, seen ?? (await currentSafe(db, await joinedSafes(db))), asked)
    })().then(
      (f) => live && setFlow(f),
      (e) => live && setFlow((f) => ({ ...f, error: said(e) })),
    )
    return () => {
      live = false
    }
  }, [])
  // the step shown takes focus at its title, as in the bar
  useEffect(() => {
    if (flow.choices) focusStep()
  }, [step, !!flow.choices])
  const picked = choiceOf(flow, flow.pick)
  const on: StepActions = {
    pick: (safe) => setFlow((f) => ({ ...f, pick: safe, chain: chainFor(choiceOf(f, safe), asked ?? f.chain), error: null })),
    pickChain: (chain) => setFlow((f) => ({ ...f, chain, error: null })),
    next: () => setStep((s) => stepAfter(s, picked, asked)),
    back: () => {
      setFlow((f) => ({ ...f, error: null }))
      setStep((s) => stepBefore(s, picked, asked))
    },
    grant: () => {
      const chain = chainFor(picked, flow.chain)
      if (!picked || chain === null || flow.busy) return
      setFlow((f) => ({ ...f, busy: true, error: null }))
      ;(async () => {
        // the member's own wallet joins the switcher's list on that network, as from the bar
        if (isSoloSafe(picked.safe, owner)) await addSafe(app.env.db, chain, picked.safe, true)
        await connectSite(app.env.db, a, picked.safe, chain)
      })().catch((e) => setFlow((f) => ({ ...f, busy: false, error: said(e) })))
    },
    cancel: () => reject(a),
  }
  return (
    <Panel testid="dapp-connect-steps">
      <FlowPanel step={step} flow={flow} owner={owner} on={on} asked={asked} />
    </Panel>
  )
}

/** What a site asks to sign: plain text, raw hex bytes, or structured typed data (TypedMessage).
 * Shared by MessageAsk and the flat wallet's FlatMessageReview. */
export function MessageBody(props: {
  view: Extract<Ask['want'], { kind: 'message' }>['view']
  chain: number
  safe: Address
  wallet: boolean
  who: 'site' | 'dapp'
  reads: PermitReads
  open: boolean
  textClass?: string
  hexClass?: string
}) {
  const { view } = props
  return (
    <>
      {view.text !== undefined && (
        <pre class={props.textClass ?? 'sign-msg__body'} data-testid="dapp-message">
          {view.text}
        </pre>
      )}
      {view.hex && (
        <p class={props.hexClass} data-testid="dapp-message">
          Bytes that aren’t text: <code>{view.hex}</code>
        </p>
      )}
      {view.typed && (
        <div data-testid="dapp-message">
          <TypedMessage typed={view.typed} chain={props.chain} safe={props.safe} wallet={props.wallet} who={props.who} reads={props.reads} open={props.open} />
        </div>
      )}
    </>
  )
}

/** A message's signature-note fold (EIP-1271 + permit facts), shared by MessageAsk and FlatMessageReview. */
export function MessageNoteFold(props: {
  summary: ComponentChildren
  permit?: NonNullable<Extract<Ask['want'], { kind: 'message' }>['view']['typed']>['permit']
  reads: PermitReads
  bodyClass?: string
  children?: ComponentChildren
}) {
  return (
    <details class="disclosure t-small" data-testid="dapp-signature-note">
      <summary class="disclosure__summary">{props.summary}</summary>
      <div class={props.bodyClass ?? 'disclosure__body t-muted'}>
        {props.permit && <PermitFacts permit={props.permit} reads={props.reads} />}
        {props.children}
      </div>
    </details>
  )
}

export function MessageAsk(props: { a: Ask; dev: SafeAccount; wallet?: boolean; network?: string; reads?: PermitReads; note?: ComponentChildren; flat?: boolean }) {
  const { a, dev } = props
  const site = a.site as Site
  const w = a.want as Extract<Ask['want'], { kind: 'message' }>
  const wallet = props.wallet ?? isSoloSafe(site.safe, getAddress(dev.owner))
  const name = useSafeNames()(site.chain, site.safe)
  const label = wallet ? TEXTS.wallet : safeLabel(site.safe, getAddress(dev.owner), name)
  const network = props.network ?? chainById(site.chain).name
  const who = a.via ? 'dapp' : 'site'
  // a permit's tokens and what the Safe holds of them: whether it is unlimited in practice (#89)
  const ownReads = usePermitReads(site.chain, site.safe, props.reads ? undefined : w.view.typed?.permit)
  const reads = props.reads ?? ownReads
  // the account, short (#81): its whole address on hover
  const account = (
    <p class="t-small" data-testid="dapp-account">
      <ShortAddr value={site.safe} /> on {network}
    </p>
  )
  // what the site asks to sign; `open`: a refused request's, itself in a fold, has no fold of its own
  const message = (open: boolean) => (
    <MessageBody
      view={w.view}
      chain={site.chain}
      safe={site.safe}
      wallet={wallet}
      who={who}
      reads={reads}
      open={open}
      textClass={props.flat ? 'tx-msg__body' : undefined}
      hexClass={props.flat ? 't-small' : undefined}
    />
  )

  // a refused request opens as a refusal: the reason and Close first, the request folded (#81)
  if (w.check?.refused) {
    const refused = (
      <RefusedMessage
        a={a}
        account={
          <p class="t-small" data-testid="dapp-account">
            {GUARD_TEXTS.askedOf(label)} <ShortAddr value={site.safe} /> on {network}
          </p>
        }
      >
        {message(true)}
      </RefusedMessage>
    )
    return props.flat ? <div class="tx-review">{refused}</div> : refused
  }

  if (props.flat) {
    const title = w.view.typed ? 'Sign typed data' : 'Sign a message'
    const meaning = w.view.typed ? 'Check the fields below before signing. No transaction is sent right now.' : null
    return (
      <div class="tx-review" data-testid="flat-site-message">
        <div class="tx-msg">
          <h2 class="tx-msg__title">{title}</h2>
          {meaning && <p class="tx-msg__meaning">{meaning}</p>}
          {message(false)}
          <div class="tx-msg__hash">
            <span class="tx-msg__hash-label">Message hash</span>
            <span class="tx-msg__hash-value" data-testid="dapp-message-hash" data-value={w.hash}>
              {w.hash}
            </span>
          </div>
          <MessageNotes a={a} />
          {/* the caution in view, never folded */}
          {props.note}
        </div>
        <div class="tx-receipt">
          <div class="tx-receipt__kv">
            <span class="tx-receipt__k">Wallet</span>
            <span class="tx-receipt__v">
              <AddrPic address={site.safe} size={16} />
              <span>Winterlock Wallet · <ShortAddr value={site.safe} /></span>
            </span>
          </div>
          {/* the EIP-1271 line in view as the fold's summary, as the release's */}
          <MessageNoteFold
            summary={TEXTS.signature(who, wallet)}
            permit={w.view.typed?.permit}
            reads={reads}
            bodyClass="disclosure__body t-muted stack stack--sm"
          >
            <p>{w.method}</p>
            {account}
          </MessageNoteFold>
        </div>
      </div>
    )
  }

  return (
    <Panel title={`Sign as ${label}`}>
      {account}
      {message(false)}
      <MessageNotes a={a} />
      {/* one line in view, the rest folded; a permit's facts too (#92 point 3, #94 point 3) */}
      <MessageNoteFold summary={TEXTS.signature(who, wallet)} permit={w.view.typed?.permit} reads={reads}>
        {props.note}
      </MessageNoteFold>
    </Panel>
  )
}

function TxAsk(props: { a: Ask; dev: SafeAccount }) {
  const { a } = props
  const site = a.site as Site
  const call = (a.want as { kind: 'tx'; call: Call }).call
  const { tokens } = useTokens(site.chain)
  const name = useSafeNames()(site.chain, site.safe)
  // the name over a transfer's recipient, on the site's network (screens/activity.tsx, usePartyNames)
  const nameOf = usePartyNames(site.chain, [])
  return (
    <Panel title={`From ${safeLabel(site.safe, getAddress(props.dev.owner), name)}`}>
      <p class="t-small">Transaction preview</p>
      <Describe d={decode(safeTx({ ...call, nonce: 0n }), site.safe).decoded} tokens={tokens} safe={site.safe} names={(a) => nameOf(a, site.chain)} />
    </Panel>
  )
}

/** One row in Connected sites, shared by ConnectedSites and the flat wallet's FlatConnectedSites. */
export function ConnectedSiteRow(props: {
  origin: string
  note?: ComponentChildren
  sees: string
  safe?: Address
  onMove?: () => void
  onDisconnect: () => void
}) {
  return (
    <p class="t-small row" data-testid="dapp-site" data-origin={props.origin}>
      <span>
        <strong>{props.origin}</strong>
        {props.note} sees {props.sees}
        {props.safe && (
          <>
            {' '}
            <ShortAddr value={props.safe} />
          </>
        )}
      </span>{' '}
      {props.onMove && (
        <>
          <button type="button" class="btn btn--secondary" data-testid="dapp-move" onClick={props.onMove}>
            Use this Safe
          </button>{' '}
        </>
      )}
      <button type="button" class="btn btn--secondary" data-testid="dapp-disconnect" onClick={props.onDisconnect}>
        Disconnect
      </button>
    </p>
  )
}

/** Empty state for Connected sites, shared by ConnectedSites and FlatConnectedSites. */
export function ConnectedSitesNone(props: { tip?: string }) {
  return (
    <p class="t-muted t-small" data-testid="dapp-sites-none">
      {props.tip ? <Term tip={props.tip}>None yet</Term> : 'None yet'}
    </p>
  )
}

export function ConnectedSites(props: { here?: { chain: number; safe: Address }; untitled?: boolean }) {
  const app = useApp()
  const [list, setList] = useState<Site[] | null>(null)
  const [n, setN] = useState(0)
  const owner = app.safeAccount ? getAddress(app.safeAccount.owner) : null
  const names = useSafeNames()
  useEffect(() => {
    sites(app.env.db).then(setList)
  }, [n])
  // a site connected, or disconnected on the site bar, while this screen shows
  useEffect(() => watchAsks(() => setN((x) => x + 1)), [])
  useEffect(() => watchSites(() => setN((x) => x + 1)), [])
  if (!ext() || list === null) return null
  return (
    <Panel title={props.untitled ? undefined : 'Connected sites'}>
      {list.length === 0 ? (
        <ConnectedSitesNone tip="A site connects through Winterlock in its list of wallets, and asks here first." />
      ) : (
        list.map((s) => {
          const same = !!props.here && s.chain === props.here.chain && s.safe.toLowerCase() === props.here.safe.toLowerCase()
          const wallet = !!owner && isSoloSafe(s.safe, owner)
          return (
            <ConnectedSiteRow
              key={s.origin}
              origin={s.origin}
              note={<ListedNote site={s.origin} />}
              sees={wallet ? TEXTS.wallet : same ? 'this Safe' : theSafe(names(s.chain, s.safe))}
              safe={same ? undefined : s.safe}
              onMove={
                props.here && !same
                  ? async () => {
                      await moveSite(app.env.db, s.origin, props.here!.chain, props.here!.safe)
                      setN((x) => x + 1)
                    }
                  : undefined
              }
              onDisconnect={async () => {
                await disconnect(app.env.db, s.origin)
                setN((x) => x + 1)
              }}
            />
          )
        })
      )}
    </Panel>
  )
}


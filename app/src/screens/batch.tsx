import { theSafe } from '../lib/wallet-view'
import { useSafeNames } from './switcher'
// A Safe's batch of dapp calls (lib/batch.ts): "Add to batch" on a site's request
// (screens/dapp-ask.tsx), a site's wallet_sendCalls, the bar that says a batch waits, and the
// batch's screen, where the member removes calls and signs them as one transaction. Also the bar
// for sites quieted after the member rejected their requests (lib/quiet.ts).

import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { type OpenBatch, addToBatch, batchCall, callsOf, noRoom, openBatch, openBatches, otherSites, watchBatches } from '../lib/batch'
import { ctxFor, safeState } from '../lib/chain'
import { chainById } from '../lib/chains'
import { type Ask, type Site, asks, begin, lastAnswer, noteAnswer, reject, setAside, watchAsks } from '../lib/dapp-ext'
import type { SafeAccount } from '../lib/db'
import { noteTokens } from '../lib/held-tokens'
import { QUIET, allowAgain, quietSites, watchQuiet } from '../lib/quiet'
import { chainRefusals, dismissChainRefusal, watchChainRefusals } from '../lib/site-chains'
import { type Call, allowedTokensOf, decode, safeTx, tokensOf } from '../lib/safe'
import { suppliesIn } from '../lib/approvals'
import type { Tokens } from './approvals'
import { isSoloSafe } from '../lib/solo'
import { Amount, Chevron, ErrorLine, HoldButton, Panel, PicAddr, Screen, ScreenFoot, ShortAddr, Term, summaryClass, useAction } from '../ui'
import { BalanceChanges } from './balance-changes'
import { BatchHow, DecodeWarnings, Describe, TEXTS as SHARED, useTokens } from './safe-shared'
import { ReadableBlock, type Reads, useReadable } from './readable'

const plural = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`

const batchPath = (chain: number, safe: Address) => `/safe/${chain}/${safe}/batch`

/** The letter on the disc of the site or dapp that asks (design/components.css, 38): its host's
 * first letter, or its name's. Decoration: the origin beside it is what to read. */
export function initial(who: string): string {
  let host = who
  try {
    host = new URL(who).hostname
  } catch {
    /* a dapp's name, not a URL */
  }
  return host.charAt(0).toUpperCase() || '?'
}

/** Re-renders when a batch changes. */
function useBatchTick(): number {
  const [n, setN] = useState(0)
  useEffect(() => watchBatches(() => setN((x) => x + 1)), [])
  return n
}

/** Permit2 names the token in the call data. Read its supply for the same allowance warning
 * here and on a single request, even when only the arguments of a call changed (#89). */
function useCallTokens(chain: number, safe: Address, calls: Call[]) {
  const t = useTokens(chain)
  const key = calls.map((c) => `${c.to}:${c.data}`).join()
  useEffect(() => {
    const ds = calls.map((c) => decode(safeTx({ ...c, nonce: 0n }), safe).decoded)
    t.want(ds.flatMap(tokensOf), ds.flatMap(allowedTokensOf))
  }, [chain, safe, key])
  return t.tokens
}

/** One call as the Safe would make it: decoded, with its description or a guess at its function
 * (`reads`, the screen's), its ETH, its warnings: "Not decoded" goes where it is described (#78). */
export function CallView(props: { call: Call; safe: Address; tokens: Tokens; reads?: Reads | null }) {
  const { call, safe } = props
  // the tokens' supplies, where read: an allowance unlimited in practice is warned of (#89)
  const d = decode(safeTx({ ...call, nonce: 0n }), safe, false, suppliesIn(props.tokens))
  return (
    <>
      <Describe d={d.decoded} tokens={props.tokens} safe={safe} reads={props.reads} />
      {/* a raw call's line says its ETH already */}
      {call.value > 0n && d.decoded.kind !== 'eth' && d.decoded.kind !== 'raw' && (
        <p class="t-small">
          With{' '}
          <strong>
            <Amount value={call.value} decimals={18} unit="ETH" round="up" />
          </strong>
          .
        </p>
      )}
      <DecodeWarnings d={d} reads={props.reads} />
    </>
  )
}

const callsOfAsk = (a: Ask): Call[] => (a.want.kind === 'tx' ? [a.want.call] : a.want.kind === 'calls' ? a.want.calls : [])

/** The sentences #76 and #79 changed here, in one place (wl-market reads them). `it`: "your wallet"
 * (the member's own) or "this Safe"; `calls`: "1 call", "3 calls". */
export const TEXTS = {
  wallet: 'your wallet',
  /** data-testid="batch-state", what "Add to batch" does with a site's calls asked together; with
   * the batch empty, or holding calls already (data-count) */
  these: (it: string) => `They go in a batch for ${it}, which you sign on the batch’s screen as one transaction.`,
  theseHolds: (it: string, calls: string) => `They go in the batch for ${it}, which holds ${calls} not signed yet: you sign them all on the batch’s screen as one transaction.`,
  /** the fold under that sentence on a site's calls (data-testid="batch-more", #87) */
  more: 'What happens next',
  /** a site's calls (data-testid="calls-summary"): one, or more (safe-shared.tsx's allOrNone) */
  oneCall: 'One call:',
  /** in that fold (data-testid="calls-site-waits") */
  siteWaits: (who: string) => `The ${who} gets its answer once the batch is sent.`,
  /** in that fold: a site's calls, estimated without the relayer's fee (data-testid="calls-fee-later") */
  feeLater: 'The relayer’s fee is quoted on the batch’s screen, with the whole batch.',
  /** a site's calls for the member's wallet before it is created (data-testid="calls-estimate-later") */
  estimateLater: (chain: string) => `Your wallet isn’t on ${chain} yet: what the batch moves is estimated on the batch’s screen, once the relayer has created your wallet.`,
  /** the batch's screen (data-testid="batch-summary"): how many calls, a term whose tip is `most`,
   * then how they go: one call, or more (safe-shared.tsx's inOrder) */
  count: (n: number) => (n === 1 ? 'One call' : `${n} calls`),
  oneOrdinary: (it: string) => `as an ordinary transaction of ${it}.`,
  most: (n: number) => `A batch takes at most ${n}.`,
  /** calls from more than one site (data-testid="batch-sites-warning"): on the screen, and its tip */
  sites: (n: number) => `Calls from ${n} sites go out as one transaction:`,
  sitesSee: 'each site can see the others’ calls',
  sitesTip: 'All of them are made or none, and each site gets the same transaction’s hash, so it can see the others’ calls.',
  /** a request whose site no longer waits (data-testid="batch-not-waiting"): on the screen, and its tip */
  notWaiting: (who: string) => `The ${who} no longer waits`,
  notWaitingTip: 'It no longer waits for an answer: its page was left, or Winterlock’s panel closed since.',
  goesUnless: (one: boolean) => (one ? ': its call goes with the batch unless you remove it.' : ': its calls go with the batch unless you remove them.'),
  /** the batch empty (data-testid="batch-empty") */
  empty: 'Nothing is in the batch: “Add to batch” on a site’s request puts its transaction here.',
  /** a request of several calls (data-testid="batch-together") */
  together: (n: number) => `${n} calls asked for together.`,
  /** a request's small button (data-testid="batch-remove") */
  remove: 'Remove',
  /** the batch's small button, in its summary (data-testid="batch-discard") */
  discard: 'Discard the batch',
  /** the way to the wallet or the Safe once the batch is sent, and from a site's answer
   * (screens/dapp-ask.tsx): the same words for the same move (#90) */
  toWallet: 'Go to your wallet',
  toSafe: 'Go to the Safe',
  /** a proposal's line (data-testid="batch-done", and the site's answer in screens/dapp-ask.tsx) */
  proposed: (nonce: number, note?: string) =>
    `Proposed at nonce ${nonce}. ${note ?? 'The other signers confirm it in Safe’s app or this app.'}`,
}

/** "Add to batch" on a site's request, as it stands for the batch of the request's Safe: the screen
 * shows its note (BatchNote) above its buttons and its button among them (BatchButton, #79). The
 * calls go in the Safe's batch, and the site waits for the batch. Another site's calls in the batch
 * make it an explicit step, with a warning, held to go on. `calls`: the calls as the screen shows
 * them (a changed approval amount, screens/approvals.tsx, goes in). */
export function useAddToBatch(a: Ask, calls: Call[], moved?: { current: Address[] }) {
  const app = useApp()
  const site = a.site as Site
  const tick = useBatchTick()
  const [b, setB] = useState<OpenBatch | null>(null)
  const act = useAction()
  useEffect(() => {
    openBatch(app.env.db, site.chain, site.safe).then(setB)
  }, [tick])
  if (!b || !calls.length) return null
  // the member's own wallet is "your wallet" (#76)
  const it = app.safeAccount && isSoloSafe(site.safe, getAddress(app.safeAccount.owner)) ? TEXTS.wallet : 'this Safe'

  async function add() {
    await act.run(async () => {
      const why = noRoom((await openBatch(app.env.db, site.chain, site.safe)).items, calls)
      if (why) throw new Error(why)
      // from here the request finishes even if its page or dapp goes (a dapp through WalletConnect
      // isn't asked again after a reload)
      await begin(a)
      await addToBatch(
        app.env.db,
        site.chain,
        site.safe,
        {
          origin: a.origin,
          ...(a.via ? { via: a.via.name } : {}),
          method: a.want.kind === 'calls' ? 'wallet_sendCalls' : 'eth_sendTransaction',
          ...(a.want.kind === 'calls' && a.want.id !== undefined ? { appId: a.want.id } : {}),
          calls: calls.map((c) => ({ to: c.to, value: c.value.toString(), data: c.data })),
        },
        { tabId: a.tabId, done: a.done, fail: a.fail },
      )
      if (moved?.current.length) await noteTokens(app.env.db, site.chain, site.safe, moved.current).catch(() => {})
      // the panel says it went in the batch (lib/dapp-ext.ts, #79)
      noteAnswer(a, { kind: 'batched', calls: callsOf((await openBatch(app.env.db, site.chain, site.safe)).items).length })
      setAside(a)
    })
  }

  return { b, calls, it, others: otherSites(b, a.origin), full: noRoom(b.items, calls), k: callsOf(b.items).length, act, add }
}

type AddState = NonNullable<ReturnType<typeof useAddToBatch>>

/** What "Add to batch" does, above the request's buttons: kept once the batch holds calls (#79).
 * `more`: the rest, folded under its one sentence (#87). `only`: it is the request's only way, a
 * site's calls, not one way among others. `relayer`: the Safe's transactions go through the
 * relayer, so the batch pays one fee where the calls alone would pay one each. */
export function BatchNote(props: { s: AddState | null; primary?: boolean; more?: ComponentChildren; only?: boolean; relayer?: boolean }) {
  const s = props.s
  if (!s) return null
  const many = s.calls.length > 1
  const holds = plural(s.k, 'call')
  return (
    <div class="batch-add" data-testid="batch-add-panel" data-count={s.k}>
      {/* a single call's batch is the foot's Add to batch alone */}
      {many && (
        <p class="t-muted t-small" data-testid="batch-state" data-only={props.only ? 'yes' : undefined} data-fee={props.relayer ? 'one' : undefined}>
          <Term tip={s.k ? TEXTS.theseHolds(s.it, holds) : TEXTS.these(s.it)}>They go in a batch</Term>
          {s.k ? `, with ${holds} in it` : ''}
        </p>
      )}
      {props.more && (
        <details class="disclosure t-small" data-testid="batch-more">
          <summary class="disclosure__summary">{TEXTS.more}</summary>
          <div class="disclosure__body">{props.more}</div>
        </details>
      )}
      {s.full ? (
        <p class={props.primary ? 'error t-small' : 't-muted t-small'} data-testid="batch-full">
          {s.full}
        </p>
      ) : (
        s.others.length > 0 && (
          <p class="error t-small" data-testid="batch-other-sites">
            The batch holds calls from {s.others.join(', ')}. Added to it, {many ? 'these calls go' : 'this call goes'} in one transaction with theirs: all of the calls are made or none,
            and each site gets the same transaction’s hash, so it can see the others’ calls.
          </p>
        )
      )}
      <ErrorLine error={s.act.error} />
    </div>
  )
}

/** "Add to batch" among the request's buttons; held when the batch holds another site's calls. */
export function BatchButton(props: { s: AddState | null; primary?: boolean }) {
  const s = props.s
  if (!s || s.full) return null
  if (s.others.length) return <HoldButton label="Hold to add to their batch" testid="batch-add-shared" disabled={s.act.busy} onDone={s.add} />
  return (
    <button type="button" class={props.primary ? 'btn btn--primary' : 'btn btn--secondary'} data-testid="batch-add" disabled={s.act.busy} onClick={s.add}>
      Add to batch
    </button>
  )
}

/** A site's wallet_sendCalls: its calls, with their descriptions and what they would move, which go
 * in the Safe's batch together (#78). */
export function CallsAsk(props: { a: Ask; dev: SafeAccount }) {
  const app = useApp()
  const { a, dev } = props
  const site = a.site as Site
  const calls = callsOfAsk(a)
  const tokens = useCallTokens(site.chain, site.safe, calls)
  const wallet = isSoloSafe(site.safe, getAddress(dev.owner))
  const name = useSafeNames()(site.chain, site.safe)
  const batch = batchCall(calls)
  const reads = useReadable(site.chain, site.safe, safeTx({ ...batch, nonce: 0n }))
  const moved = useRef<Address[]>([])
  const adding = useAddToBatch(a, calls, moved)
  // the Safe's nonce, to run the calls at (screens/balance-changes.tsx); null: no Safe there yet
  const [nonce, setNonce] = useState<bigint | null | undefined>(undefined)
  useEffect(() => {
    let live = true
    ;(async () => {
      const ctx = await ctxFor(app.env.db, site.chain)
      const code = await ctx.client.getCode({ address: site.safe })
      const n = !code || code === '0x' ? null : BigInt((await safeState(ctx, site.safe)).nonce)
      if (live) setNonce(n)
    })().catch(() => live && setNonce(undefined))
    return () => {
      live = false
    }
  }, [])
  return (
    <Panel title={`From ${wallet ? TEXTS.wallet : theSafe(name)}`}>
      <p class="t-small" data-testid="dapp-account">
        <PicAddr value={site.safe} copy /> on {chainById(site.chain).name}
      </p>
      {/* what the calls do leads, on the dusk band as a transaction's summary does; each call's own
          summary in it stays plain (design/components.css, 35) */}
      <div class={summaryClass(true)}>
        <p data-testid="calls-summary">{calls.length === 1 ? TEXTS.oneCall : SHARED.allOrNone(calls.length)}</p>
        {calls.length > 1 && <BatchHow wallet={wallet} />}
        <ol class="calls">
          {calls.map((c, i) => (
            <li key={i} data-testid="ask-call">
              <CallView call={c} safe={site.safe} tokens={tokens} reads={reads} />
            </li>
          ))}
        </ol>
      </div>
      <ReadableBlock reads={reads} />
      {typeof nonce === 'bigint' && <BalanceChanges chain={site.chain} safe={site.safe} tx={safeTx({ ...batch, nonce })} wallet={wallet} onTokens={(tokens) => { moved.current = tokens }} />}
      {nonce === null && (
        <p class="t-muted t-small" data-testid="calls-estimate-later">
          {TEXTS.estimateLater(chainById(site.chain).name)}
        </p>
      )}
      {/* one sentence before the button, the rest folded (#87) */}
      <BatchNote
        s={adding}
        primary
        only
        more={
          <>
            {typeof nonce === 'bigint' && (
              <p class="t-muted" data-testid="calls-fee-later">
                {TEXTS.feeLater}
              </p>
            )}
            <p class="t-muted" data-testid="calls-site-waits">
              {TEXTS.siteWaits(a.via ? 'dapp' : 'site')}
            </p>
          </>
        }
      />
      {/* the last call, pinned, as on every request (design/components.css, 28) */}
      <ScreenFoot testid="dapp-foot">
        <BatchButton s={adding} primary />
        <button type="button" class="btn btn--secondary" data-testid="dapp-reject" onClick={() => reject(a)}>
          Reject
        </button>
      </ScreenFoot>
    </Panel>
  )
}

/** On every screen: the batches waiting to be signed, the sites quieted now, and the sites refused
 * an L2 (lib/site-chains.ts). */
export function BatchBar() {
  const app = useApp()
  const tick = useBatchTick()
  const [q, setQ] = useState(0)
  const [list, setList] = useState<OpenBatch[]>([])
  const names = useSafeNames()
  useEffect(() => watchQuiet(() => setQ((x) => x + 1)), [])
  useEffect(() => watchAsks(() => setQ((x) => x + 1)), [])
  useEffect(() => watchChainRefusals(() => setQ((x) => x + 1)), [])
  const refused = chainRefusals()
  useEffect(() => {
    openBatches(app.env.db).then(setList, () => setList([]))
  }, [tick])
  const quiet = quietSites()
  // the bar goes when the first quiet period ends
  useEffect(() => {
    if (!quiet.length) return
    const t = setTimeout(() => setQ((x) => x + 1), Math.max(1000, quiet[0].until - Date.now() + 500))
    return () => clearTimeout(t)
  }, [q, quiet.length])
  const owner = app.safeAccount ? getAddress(app.safeAccount.owner) : null
  const here = location.hash.toLowerCase()
  // a request's screen says what its batch holds, and an answer's screen opens it (#79)
  const asking = here === '#/dapp' && (asks().length > 0 || !!lastAnswer())
  const shown = list.filter((b) => here !== `#${batchPath(b.chain, b.safe)}`.toLowerCase() && !asking)
  if (!shown.length && !quiet.length && !refused.length) return null
  return (
    <div class="alerts">
      {shown.map((b) => {
        const n = callsOf(b.items).length
        return (
          <a key={`${b.chain}:${b.safe}`} class="screen-bar__alert" href={`#${batchPath(b.chain, b.safe)}`} data-testid="batch-bar" data-count={n}>
            <span>
              Batch for {owner && isSoloSafe(b.safe, owner) ? TEXTS.wallet : <>{theSafe(names(b.chain, b.safe))} <ShortAddr value={b.safe} /></>}: {plural(n, 'call')}, not signed yet
            </span>
            <Chevron class="screen-bar__icon" />
          </a>
        )
      })}
      {quiet.map((s) => (
        <p key={s.origin} class="note note--pending t-small" data-testid="quiet-bar" data-origin={s.origin}>
          You rejected {QUIET.rejects} requests from {s.origin} within two minutes: its requests are refused without being shown until{' '}
          {new Date(s.until).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}.{' '}
          <button type="button" class="btn btn--secondary" data-testid="quiet-allow" onClick={() => allowAgain(s.origin)}>
            Allow them again
          </button>
        </p>
      ))}
      {refused.map((r) => (
        <p key={`${r.origin} ${r.chain}`} class="note note--pending t-small" data-testid="site-chain-refused" data-origin={r.origin}>
          {r.origin} asked to use {r.chain}, and was refused. {r.why}{' '}
          <button type="button" class="btn btn--secondary" data-testid="site-chain-ok" onClick={() => dismissChainRefusal(r)}>
            OK
          </button>
        </p>
      ))}
    </div>
  )
}

/** Read-only list of queued calls. */
export function BatchScreen(props: { chain: number; safe: Address }) {
  const app = useApp()
  const chain = props.chain
  const safe = getAddress(props.safe)
  const tick = useBatchTick()
  const [b, setB] = useState<OpenBatch | null>(null)
  const calls = b ? callsOf(b.items) : []
  const tokens = useCallTokens(chain, safe, calls)
  // what the descriptions say of the calls, each with its call (#78)
  const reads = useReadable(chain, safe, calls.length ? safeTx({ ...batchCall(calls), nonce: 0n }) : undefined)

  useEffect(() => {
    openBatch(app.env.db, chain, safe).then(setB)
  }, [tick])
  const name = useSafeNames()(chain, safe)
  return (
    <Screen title={`Batch for ${theSafe(name)}`} back={`/safe/${chain}/${safe}`}>
      <p class="t-small">Batch preview</p>
      {calls.map((call, i) => <CallView key={i} call={call} safe={safe} tokens={tokens} reads={reads} />)}
      {!calls.length && <p>{TEXTS.empty}</p>}
    </Screen>
  )
}

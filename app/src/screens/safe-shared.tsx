// What a Safe's home (safe-home.tsx) and its transaction screen (transaction.tsx) share, and other
// screens use too: a chain's tokens, the relayer's offer on a chain, what a transaction does, and the
// lines about the queues.

import { type ComponentChildren, Fragment } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { useApp } from '../app'
import { type ChainOffer, chainOffer } from '../lib/relayer'
import { ctxFor } from '../lib/chain'
import { chainById } from '../lib/chains'
import { tokenInfos } from '../lib/flows'
import type { Away } from '../lib/queues'
import { type SignatureView, countingOnlyAtRelayer } from '../lib/queue-view'
import { type Decoded, type Decoding, NOT_DECODED } from '../lib/safe'
import type { Source } from '../lib/service'
import type { PartyName } from '../lib/activity'
import { shortAddress } from '../lib/wallet-view'
import { ApprovalLine, type Tokens } from './approvals'
import { exactUnits } from '../lib/safe'
import type { Held } from '../lib/held-tokens'
import { isIn, namedTokens } from '../lib/hidden-tokens'
import { type Quotes, changeText, dayChangeOf, emptyRows, feeUsdText, nativeUsdFor, usdOf, usdText } from '../lib/prices'
import { tokenLogo } from '../lib/token-logos'
import { AddrFull, Amount, NetworkMark, Panel, PicAddr, Term, summaryClass } from '../ui'
import { namesOf, shownName } from '../lib/account-networks'
import { amountAttrs, rowUnits } from '../lib/amounts'
import { amountFigure } from '../lib/poster-figure'
import { callKey, undescribed } from '../lib/readable'
import { isSoloSafe } from '../lib/solo'
import { CallReading, type Reads } from './readable'
import { SelfCall } from './safe-undo'

/** How a batch's calls are made, after their count. */
const IN_ORDER = 'made in this order: all of them or none.'

/** The sentences this file adds or changes (#69, #76), in one place for the wording read. */
export const TEXTS = {
  /** valid signatures only the relayer's queue holds: null for the member's own owner's, else the
   * short address of the owner */
  onlyAtRelayer: (who: (string | null)[]) =>
    who.length === 1
      ? `${who[0] === null ? 'Your signature' : `Another signer’s signature (${who[0]})`} is only in the relayer’s queue: Safe’s app doesn’t show it, so co-signers who use Safe’s app see one valid signature fewer.`
      : `${who.length} valid signatures (${who.map((w) => w ?? 'yours').join(', ')}) are only in the relayer’s queue: Safe’s app doesn’t show them, so co-signers who use Safe’s app see ${who.length} fewer.`,
  /** #88: a queue lists other fields under the hash than those that give it (data-testid="fields-differ",
   * data-source): the queues by name, never who runs them */
  queueName: { relayer: 'the relayer’s queue', service: 'Safe’s service' },
  /** the warning's heading: on the transaction's screen (a box, data-testid="fields-wrong"), or on
   * the queue's entry (`entry`, a red line) */
  fieldsWrongTitle: (names: string[], entry: boolean) => {
    const who = names.join(' and ')
    return `${who[0].toUpperCase()}${who.slice(1)} ${names.length === 1 ? 'lists' : 'list'} wrong details for ${entry ? 'it' : 'this transaction'}`
  },
  fieldsWrong: (n: number) =>
    `${n === 1 ? 'It lists' : 'They list'} other fields under its SafeTx hash, fields that don’t give that hash. They aren’t shown here, and nothing signed here uses them: what is shown are the fields that match the hash. A queue that does this is broken, or not to be trusted.`,
  fieldsWrongEntry: 'They aren’t shown, and nothing signed here uses them.',
  /** a raw call nothing describes or names (no data-named) */
  cantSay: 'The app can’t say what it does.',
  /** the fold under a described call: its address, ETH, selector and data (data-testid="raw-call") */
  rawCall: 'The call as it is',
  /** the fold under a raw call: its data */
  rawData: (bytes: number) => `Raw data (${bytes} bytes)`,
  /** in the fold under a described call, before its data (data-testid="raw-call-data") */
  callData: (bytes: number) => `Data (${bytes} bytes):`,
  /** a batch's calls (data-testid="batch-kind"), here, on a site's request and on the batch's screen */
  allOrNone: (n: number) => `${n} calls, ${IN_ORDER}`,
  /** the same after a count of its own (the batch's screen, data-testid="batch-summary") */
  inOrder: IN_ORDER,
  /** behind a fold under it (data-testid="batch-how"): `it` is "your wallet" or "the Safe" */
  batchHowTitle: 'How',
  /** under a quote's cost (data-testid="tx-details"): what the member can't act on (#79) */
  details: 'Details',
  nonce: 'Nonce',
  /** under Details on a signing screen whose summary shows one amount on its poster (#202) */
  exactAmount: 'Exact amount',
  batchHow: (it: string) => `One transaction of ${it}: a delegatecall to Safe’s MultiSendCallOnly contract, which can only make calls.`,
  /** a token's title in what a Safe holds (data-testid="held-token") */
  heldTitle: (exact: string, symbol: string, token: string) => `${exact} ${symbol}, the token at ${token}`,
  /** the folds at the end of Home's tokens (#171): those that look like spam, and those the
   * member hid (data-testid="tokens-other", "tokens-hidden") */
  otherTokens: 'Other tokens',
  hiddenTokens: 'Hidden tokens',
  fold: (name: string, n: number) => `${name} (${n})`,
  /** what a team Safe's address holds on networks where no Safe stands (#200; data-testid=
   * "held-apart"): the group's heading, and its note naming them */
  apartHead: 'Not in the balance',
  apart: (networks: string) => `No Safe is set up at this address on ${networks}, so these funds can’t be moved yet.`,
  /** the tip of a recipient's ENS name */
  ens: 'Its ENS name, chosen by whoever controls the address. The address is what counts.',
}

/** The symbols and decimals of the tokens a screen names, each once, read together (tokenInfos:
 * those this browser keeps not read, the tokens the app knows in one call, each other token in a call
 * of its own). `supply`: the tokens whose allowances the screen weighs (lib/safe.ts,
 * allowedTokensOf), their totalSupply() too (#89). */
export function useTokens(chain: number) {
  const app = useApp()
  const [tokens, setTokens] = useState<Tokens>({})
  async function want(asked: Address[], supply: Address[] = []) {
    const weighs = (t: Address) => supply.some((s) => s.toLowerCase() === t.toLowerCase())
    const each = [...new Map(asked.map((t) => [t.toLowerCase(), t])).values()].filter((t) => !tokens[t.toLowerCase()] || (weighs(t) && tokens[t.toLowerCase()].supply === undefined))
    if (!each.length) return
    try {
      const infos = await tokenInfos(await ctxFor(app.env.db, chain), each, { db: app.env.db, supply: each.filter(weighs) })
      setTokens((y) => ({ ...y, ...Object.fromEntries(each.flatMap((t, i) => (infos[i] ? [[t.toLowerCase(), { ...y[t.toLowerCase()], ...infos[i] }]] : []))) }))
    } catch {
      /* shown raw */
    }
  }
  return { tokens, want }
}

/** The relayer's offer on a chain (lib/relayer.ts): undefined while it is read, null if it isn't.
 * Where its setups are free, a Winterlock Wallet can be created now; elsewhere its first transfer
 * creates it, and the screens say which. */
export function useChainOffer(chain: number): ChainOffer | null | undefined {
  const app = useApp()
  const [offer, setOffer] = useState<ChainOffer | null | undefined>(undefined)
  useEffect(() => {
    let live = true
    chainOffer(app.env.db, chain).then(
      (o) => live && setOffer(o),
      () => live && setOffer(null),
    )
    return () => {
      live = false
    }
  }, [chain])
  return offer
}

/** Whether Safe's service serves the chain, as the screens tell it: not where the chain has none,
 * nor where the relayer's terms say its queue is the only one there (onlyQueue). Undefined while
 * the terms are read; a chain with a service counts as served if they can't be read. */
export function useSafeService(chain: number): boolean | undefined {
  const offer = useChainOffer(chain)
  if (!chainById(chain).service) return false
  if (offer === undefined) return undefined
  return !offer?.onlyQueue
}

/** Under a quote's cost, folded: what the member can't act on, its nonce first (#79). `summary`:
 * the fold's name where another "Details" is on the same screen (#91). `amount`: the single amount
 * on the summary's poster, exact under the nonce (ExactAmount; #202). */
export function TxDetails(props: { nonce: bigint; summary?: string; amount?: PosterValue | null; children?: ComponentChildren }) {
  return (
    <details class="disclosure t-small" data-testid="tx-details">
      <summary class="disclosure__summary">{props.summary ?? TEXTS.details}</summary>
      <div class="disclosure__body">
        <dl class="kv">
          <dt>{TEXTS.nonce}</dt>
          <dd>
            <code data-testid="tx-nonce">{String(props.nonce)}</code>
          </dd>
          {props.amount && <ExactAmount {...props.amount} />}
          {props.children}
        </dl>
      </div>
    </details>
  )
}

/** The jargon of a batch, behind a fold (#79): how its calls go out. */
export function BatchHow(props: { wallet: boolean }) {
  return (
    <details class="disclosure t-small" data-testid="batch-how">
      <summary class="disclosure__summary">{TEXTS.batchHowTitle}</summary>
      <div class="disclosure__body">
        <p class="t-muted">{TEXTS.batchHow(props.wallet ? 'your wallet' : 'the Safe')}</p>
      </div>
    </details>
  )
}

/** A call's warnings from the decoder, under the call (data-testid="decode-warning"): its "Not
 * decoded" gone where the screen's reading describes it (lib/readable.ts, undescribed; #78). */
export function DecodeWarnings(props: { d: Decoding; reads?: Reads | null; keep?: (w: string) => boolean }) {
  const keep = props.keep ?? (() => true)
  return (
    <>
      {undescribed(props.d, props.reads?.names ?? new Map())
        .filter(keep)
        .map((w) => (
          <p key={w} class="error t-small" data-testid="decode-warning" data-not-decoded={w.endsWith(NOT_DECODED) ? 'yes' : undefined}>
            {w}
          </p>
        ))}
    </>
  )
}

/** What a transaction does, as decode reads it. `reads`: what the screen read of its raw calls
 * (screens/readable.tsx, useReadable): each call's description or guess goes with the call, and a
 * call it describes or names by a guess isn't called unreadable here (#76, #78). `wallet`: the Safe
 * is the member's own, "your wallet" (#76, #80); where it isn't given, it is worked out here.
 * `warnings`: a batch's calls each say their own warnings under them, as a site's batch does; the
 * screen lists the rest (lib/readable.ts, notOfCalls; #87). `lead`: the summary at the top of a
 * signing screen, on dusk (summaryClass); what it nests stays plain. `names`: the name over a
 * transfer's recipient, as the screen names a party on its network (screens/activity.tsx,
 * usePartyNames): in a list before its picture and short address (ListedTo), where the screen reads
 * its calls before its ENS name. */
export function Describe(props: { d: Decoded; tokens: Tokens; safe: Address; reads?: Reads | null; wallet?: boolean; warnings?: boolean; lead?: boolean; names?: (a: Address) => PartyName | null }) {
  const app = useApp()
  const d = props.d
  // the member's own Safe is "your wallet" (#76)
  const wallet = props.wallet ?? (!!app.safeAccount && isSoloSafe(props.safe, getAddress(app.safeAccount.owner)))
  const cls = summaryClass(props.lead)
  if (d.kind === 'cancel') return <p>Cancel: an empty transaction that only uses up this nonce.</p>
  if (d.kind === 'eth')
    return (
      <SendTo to={d.to} reads={props.reads} lead={props.lead} poster={props.lead} name={props.names?.(d.to)}>
        Send{' '}
        {props.lead ? (
          <PosterAmount value={d.value} decimals={18} unit="ETH" />
        ) : (
          <strong class="tx-summary__amount">
            <Amount value={d.value} decimals={18} unit="ETH" round="up" />
          </strong>
        )}{' '}
        to
      </SendTo>
    )
  if (d.kind === 'erc20') {
    const t = props.tokens[d.token.toLowerCase()]
    return (
      <SendTo to={d.to} reads={props.reads} lead={props.lead} poster={!!t && props.lead} name={props.names?.(d.to)}>
        Send{' '}
        {t && props.lead ? (
          <PosterAmount value={d.amount} decimals={t.decimals} unit={t.symbol} />
        ) : (
          <strong class="tx-summary__amount">{t ? <Amount value={d.amount} decimals={t.decimals} unit={t.symbol} round="up" /> : `${d.amount} units of token ${d.token}`}</strong>
        )}
        {t && (
          <span class="t-muted t-small">
            {' '}
            (token <PicAddr value={d.token} copy={!!props.reads} />)
          </span>
        )}{' '}
        to
      </SendTo>
    )
  }
  if (d.kind === 'approve')
    return (
      <div class={cls} data-testid="tx-summary">
        <p>
          <span class="state-mark state-mark--chip state-mark--pending">approval</span> Approves transaction <code>{d.hash.slice(0, 10)}…</code> of the Safe <PicAddr value={d.to} /> (approveHash): the board shows that
          transaction before it signs.
        </p>
        {props.reads && <AddrFull value={d.to} label="Safe" />}
      </div>
    )
  // the spender checked and named where the screen read the transaction (#92, #87)
  if (d.kind === 'allowance')
    return <ApprovalLine approval={{ kind: 'erc20', how: 'approve', token: d.token, spender: d.spender, amount: d.amount }} tokens={props.tokens} wallet={wallet} chain={props.reads?.ctx.chain} safe={props.safe} lead={props.lead} />
  if (d.kind === 'approval') return <ApprovalLine approval={d.approval} tokens={props.tokens} wallet={wallet} chain={props.reads?.ctx.chain} safe={props.safe} lead={props.lead} />
  if (d.kind === 'batch')
    return (
      <div class={cls} data-testid="tx-summary">
        <p data-testid="batch-kind">
          <span class="state-mark state-mark--chip">batch</span> {TEXTS.allOrNone(d.calls.length)}
        </p>
        <BatchHow wallet={wallet} />
        <ol class="calls">
          {d.calls.map((c, i) => (
            <li key={i} data-testid="batch-call">
              <Describe d={c.decoding.decoded} tokens={props.tokens} safe={props.safe} reads={props.reads} wallet={wallet} names={props.names} />
              {props.warnings && <DecodeWarnings d={c.decoding} reads={props.reads} />}
            </li>
          ))}
        </ol>
      </div>
    )
  if (d.kind === 'exec')
    return (
      <div class={cls} data-testid="tx-summary">
        <p>
          <span class="state-mark state-mark--chip state-mark--pending">execution</span> Executes a transaction of the Safe <PicAddr value={d.to} /> (execTransaction, with {d.signatures} bytes of signatures), at that
          Safe’s nonce when it runs:
        </p>
        {props.reads && <AddrFull value={d.to} label="Safe" />}
        <div data-testid="tx-executed">
          <Describe d={d.inner.decoded} tokens={props.tokens} safe={d.to} reads={props.reads} names={props.names} />
        </div>
      </div>
    )
  if (d.kind === 'owners') {
    const ch = d.change
    // a list's rows are links, so there it is short
    const signer = (a: Address, testid: string, label?: string) =>
      props.reads ? (
        <AddrFull value={a} label={label} testid={testid} />
      ) : (
        <p class="t-small" data-testid={testid} data-value={a}>
          {label && `${label}: `}
          <PicAddr value={a} />
        </p>
      )
    return (
      <div class={cls} data-testid="tx-summary" data-change={ch.kind}>
        <p>
          <span class="state-mark state-mark--chip state-mark--danger">signers</span> {ch.kind === 'add' && <>Adds a signer, and sets the threshold to <strong class="tx-summary__amount">{ch.threshold}</strong>:</>}
          {ch.kind === 'remove' && <>Removes a signer, and sets the threshold to <strong class="tx-summary__amount">{ch.threshold}</strong>:</>}
          {ch.kind === 'swap' && <>Replaces a signer with another:</>}
          {ch.kind === 'threshold' && (
            <>
              Sets the threshold to <strong class="tx-summary__amount">{ch.threshold}</strong>: that many signers must sign each transaction.
            </>
          )}
        </p>
        {(ch.kind === 'add' || ch.kind === 'remove') && signer(ch.owner, 'change-owner')}
        {ch.kind === 'swap' && (
          <>
            {signer(ch.oldOwner, 'change-old-owner', 'Out')}
            {signer(ch.newOwner, 'change-owner', 'In')}
          </>
        )}
      </div>
    )
  }
  if (d.kind === 'self') return <SelfCall d={d} lead={props.lead} whole={!!props.reads} />
  const k = callKey(d.to, d.value, d.data)
  const name = props.reads?.names.get(k)
  // where it signs, the contract whole under the line
  const contract = props.reads && <AddrFull value={d.to} label="Contract" testid="raw-call-to" />
  const call = (
    <>
      Calls <PicAddr value={d.to} />
      {d.value > 0n && (
        <>
          {' '}
          with <Amount value={d.value} decimals={18} unit="ETH" round="up" />
        </>
      )}
      , function <code>{d.selector}</code>.
    </>
  )
  // a description leads, and the raw call goes in a fold under it (#78, #83); else the raw call,
  // with why there is none and any guess at its function's name under it
  return (
    <div class={cls} data-testid="tx-summary" data-named={name?.described ? 'described' : name?.guesses.length ? 'guess' : undefined}>
      {name?.described ? (
        <>
          <CallReading reads={props.reads} k={k} />
          <details class="disclosure" data-testid="raw-call">
            <summary class="disclosure__summary">{TEXTS.rawCall}</summary>
            <div class="disclosure__body">
              <p class="t-small t-muted">{call}</p>
              {contract}
              {/* its data where it is more than the function's selector, said above (#87) */}
              {d.data.length > d.selector.length && (
                <p class="t-small" data-testid="raw-call-data">
                  <span class="t-muted">{TEXTS.callData((d.data.length - 2) / 2)}</span> <code>{d.data}</code>
                </p>
              )}
            </div>
          </details>
        </>
      ) : (
        <>
          <p>
            <span class="state-mark state-mark--chip state-mark--danger">raw call</span> {call}
            {name?.guesses.length ? '' : ` ${TEXTS.cantSay}`}
          </p>
          {contract}
          <CallReading reads={props.reads} k={k} />
          <details class="disclosure" data-testid="raw-call">
            <summary class="disclosure__summary">{TEXTS.rawData((d.data.length - 2) / 2)}</summary>
            <div class="disclosure__body">
              <code class="t-small">{d.data}</code>
            </div>
          </details>
        </>
      )}
    </div>
  )
}

/** A single amount on a signing screen's poster: its value, its decimals and its unit. */
export type PosterValue = { value: bigint; decimals: number; unit: string }

/** The amount a signing screen's summary puts on its poster (Describe, `lead`): a transfer of ETH,
 * or of a token whose symbol and decimals were read; else null. */
export function posterOf(d: Decoded, tokens: Tokens): PosterValue | null {
  if (d.kind === 'eth') return { value: d.value, decimals: 18, unit: 'ETH' }
  const t = d.kind === 'erc20' ? tokens[d.token.toLowerCase()] : undefined
  return d.kind === 'erc20' && t ? { value: d.amount, decimals: t.decimals, unit: t.symbol } : null
}

/** A single amount that leads a signing screen's summary, as the poster figure (design/components.css,
 * "A transaction's summary", the poster amount): the posters' rule, rounded up as what leaves is
 * (lib/poster-figure.ts, amountFigure): at most six decimals, below 0.00001 "< 0.00001", typed on
 * Send's review too; on one line in the 320 px side panel at 72, 48 or 24 px, the largest it fits,
 * past that in compact notation from a billion, a symbol too long cut; every digit in the figure's
 * ink, the unit after it at half its size; exact in its title and data-value, as Amount's. Where
 * the figure isn't the exact amount, a screen reader reads the exact one in its place, and Details
 * lists it (ExactAmount; #202). */
export function PosterAmount(props: PosterValue) {
  const fit = amountFigure(props.value, props.decimals, props.unit, 'up')
  const attrs = amountAttrs(props.value, props.decimals, props.unit)
  const figure = (
    <>
      {fit.text} <span class="poster__unit">{fit.unit}</span>
    </>
  )
  if (!fit.rounded)
    return (
      <strong class={fit.cls} {...attrs}>
        {figure}
      </strong>
    )
  return (
    <strong class={fit.cls} {...attrs}>
      <span aria-hidden="true">{figure}</span>
      <span class="sr-only">{attrs.title}</span>
    </strong>
  )
}

/** The exact amount of the poster's figure, a row of a signing screen's Details (data-testid=
 * "tx-exact-amount"), and of a token's page's facts (`testid`): every digit, in the mono face, its
 * unit after it, the two one phrase with its space, so it is there without a tip (#202). */
export function ExactAmount(props: PosterValue & { testid?: string }) {
  return (
    <>
      <dt>{TEXTS.exactAmount}</dt>
      <dd data-testid={props.testid ?? 'tx-exact-amount'} data-value={props.value.toString()}>
        <span>
          <code>{exactUnits(props.value, props.decimals)}</code> {props.unit}
        </span>
      </dd>
    </>
  )
}

/** Who signs a proposed change, and who submits it after signing. */
export function SigningNote(props: { solo: boolean }) {
  return (
    <p class="t-muted t-small">
      This browser signs with a one-time key.{' '}
      {props.solo
        ? 'The app hands the transaction to the relayer, which sends it at once. The Safe needs no other signature.'
        : 'The app posts the proposal to Safe’s Transaction Service. Nothing changes until enough signers confirm it and it is handed to the relayer.'}
    </p>
  )
}

/** The queues that didn't answer, and what the list then is. `shared`: a Safe with more than one
 * owner, whose co-signers may read Safe's service. */
/** An error's words as a sentence: with its closing full stop, as the text after it starts anew. */
const sentence = (words: string) => (/[.!?…]$/.test(words.trim()) ? words.trim() : `${words.trim()}.`)

export function QueuesAway(props: { away: Away[]; shared: boolean }) {
  const relayer = props.away.find((a) => a.source === 'relayer')
  const service = props.away.find((a) => a.source === 'service')
  return (
    <>
      {relayer && (
        <p class="t-small error" data-testid="queue-away" data-source="relayer">
          {sentence(relayer.error)} This list comes from Safe’s service. Signing can resume when the relayer’s queue responds. Winterlock records each signature there first.
        </p>
      )}
      {service && props.shared && (
        <p class="t-small t-muted" data-testid="queue-away" data-source="service">
          Safe’s Transaction Service doesn’t answer: this list is the relayer’s queue.
        </p>
      )}
    </>
  )
}

/** For a Safe with more than one owner: what Safe's service doesn't hold, which co-signers who
 * use Safe's app don't see. Of the signatures, only those that count matter there
 * (queue-view.ts's countingOnlyAtRelayer): each is named. */
export function NotAtService(props: { held: string[]; signatures: SignatureView[]; service: boolean | undefined }) {
  // nothing to say where Safe's app doesn't serve the chain (useSafeService), or while that is read
  if (!props.service) return null
  if (!props.held.includes('relayer')) return null
  if (!props.held.includes('service'))
    return (
      <span class="t-small t-muted" data-testid="not-at-service" data-what="transaction">
        Only in the relayer’s queue.
      </span>
    )
  const only = countingOnlyAtRelayer(props.signatures)
  if (!only.length) return null
  return (
    <span class="t-small t-muted" data-testid="not-at-service" data-what="signatures" data-n={only.length} data-signers={only.map((v) => v.shown).join(' ')}>
      {TEXTS.onlyAtRelayer(only.map((v) => (v.role === 'you' ? null : shortAddress(v.shown))))}
    </span>
  )
}

/** Where a queue lists other fields under the transaction's SafeTx hash than the ones shown, which
 * hash to it (queues.ts's mergeChecked): a warning, as the other refusals are (#88). `panel`: the
 * transaction's screen, a box of its own; else, on the queue's entry, a red line and a small one. */
export function FieldsDiffer(props: { other?: Source[]; panel?: boolean }) {
  if (!props.other?.length) return null
  const names = props.other.map((x) => TEXTS.queueName[x === 'relayer' ? 'relayer' : 'service'])
  if (props.panel)
    return (
      <Panel title={TEXTS.fieldsWrongTitle(names, false)} tone="danger" testid="fields-wrong">
        <p class="t-small" data-testid="fields-differ" data-source={props.other.join(' ')}>
          {TEXTS.fieldsWrong(names.length)}
        </p>
      </Panel>
    )
  return (
    <>
      <span class="error" data-testid="fields-differ" data-source={props.other.join(' ')}>
        {TEXTS.fieldsWrongTitle(names, true)}
      </span>
      <span class="t-small t-muted">{TEXTS.fieldsWrongEntry}</span>
    </>
  )
}

/** A transfer's line and its recipient: on a screen that signs (one that reads the calls, `reads`),
 * the recipient whole in blocks with its ENS name over it; in a list, cut short, its name before
 * it (ListedTo; `name`, what Describe's `names` gives it). `lead`: Describe's. `poster`: its amount
 * is the poster figure (PosterAmount), so its line puts each of its parts on a line of its own
 * (.tx-summary__poster). */
function SendTo(props: { to: Address; reads?: Reads | null; children: ComponentChildren; lead?: boolean; poster?: boolean; name?: PartyName | null }) {
  const line = props.poster ? 'tx-summary__poster' : undefined
  if (!props.reads)
    return (
      <div class={summaryClass(props.lead)} data-testid="tx-summary">
        <p class={line}>
          {props.children} <ListedTo to={props.to} name={props.name ?? null} />
        </p>
      </div>
    )
  const ens = props.reads.ctx.names[props.to.toLowerCase()]
  return (
    <div class={summaryClass(props.lead)} data-testid="tx-summary">
      <p class={line}>{props.children}</p>
      <div data-testid="tx-to" data-address={props.to}>
        <AddrFull
          value={props.to}
          name={
            // the member's own name for it (Describe's `names`) before its ENS name
            props.name && props.name.from !== 'ens' ? (
              <span data-testid="tx-to-name" data-from={props.name.from}>
                {props.name.name}
              </span>
            ) : (
              ens && <Term tip={TEXTS.ens}>{ens}</Term>
            )
          }
        />
      </div>
    </div>
  )
}

/** A recipient in a list (SendTo without reads, as on the waiting screen; #283): its name before its
 * picture and short address, as the screen names it on its network (`name`; Describe's `names`):
 * one of the member's own accounts there or their Winterlock signer, else their address book's
 * name; the picture and address alone where nothing names it. */
function ListedTo(props: { to: Address; name: PartyName | null }) {
  const name = props.name
  return (
    <>
      {name && (
        <strong data-testid="tx-to-name" data-from={name.from}>
          {name.name}
        </strong>
      )}{' '}
      <PicAddr value={props.to} />
    </>
  )
}

/** A fee's value in dollars, on a line of its own under the fee in a review (design/components.css,
 * 35, .fee-usd): `wei` of the chain's ETH at its price now (lib/prices.ts, nativeUsdFor), small and
 * muted. Nothing where the chain has no prices (a test network), while the price service is off,
 * or until the price is read. */
export function FeeUsd(props: { chain: number; wei: bigint }) {
  const { env } = useApp()
  const [price, setPrice] = useState<number | null>(null)
  useEffect(() => {
    let live = true
    setPrice(null)
    nativeUsdFor(env.db, props.chain).then(
      (p) => live && setPrice(p),
      () => live && setPrice(null),
    )
    return () => {
      live = false
    }
  }, [props.chain])
  if (price === null) return null
  const usd = feeUsdText(props.wei, price)
  return (
    <>
      {' '}
      <span class="fee-usd" data-testid="fee-usd" data-usd={usd}>
        ${usd}
      </span>
    </>
  )
}

/** A token's page on `safe`'s home on `chain`, the network that Home acts on (screens/token.tsx):
 * `token` its contract, null for the network's ETH; `on`, the token's network where it is another,
 * so the page and its way back stay on that Home (#195). */
export const tokenPage = (chain: number, safe: Address, token: Address | null, on?: number) => `/safe/${chain}/${safe}/token/${token ?? 'native'}${on !== undefined && on !== chain ? `/${on}` : ''}`

/** What an account holds on one network, as Home lists it (TokenList): its ETH, the relayer's USDC
 * there (`usdcToken`) and its balance of it, the other tokens it holds there by where Home lists them
 * (lib/held-tokens.ts, sortedHoldings: `held` in the list, `other`, `hidden`), and every token the
 * member hid there, held or not (`hide`). */
export interface Holdings {
  chain: number
  eth: bigint
  usdc: bigint | null
  usdcToken: Address | null
  held: Held[]
  other?: Held[]
  hidden?: Held[]
  hide?: readonly Address[]
}

/** What a Safe holds, a row for each asset on each network as a wallet lists them
 * (design/components.css, "Wallet home" and 49): the network Home acts on first (`chain`: its ETH,
 * the relayer's USDC where it holds some, then the other tokens it is known to hold), then each of
 * the `others` the account is on (#195), its ETH only where it holds some; the same token on two
 * networks is two rows, never one (Max, Q62). Each row has the token's logo where its chain has a
 * file for it (lib/token-logos.ts), its network's logo on it, the network's name in the logo's tip
 * and for a screen reader (Q121), and is one link to the token's page on its network (tokenPage; components.css,
 * 47). A wallet that holds nothing anywhere lists the tokens lib/prices.ts's emptyRows names at 0 on
 * the network Home acts on, so its home isn't empty, once its tokens have been `read`. With `quotes`
 * (lib/prices.ts), a token with a price shows its value in dollars under its amount and its price's
 * change over 24 hours under its symbol; one without shows its amount alone. The rows stand on the
 * night with no rules between them (.token-list). After the list, two quiet folds (#171;
 * lib/hidden-tokens.ts), each only where it has a token: "Other tokens (n)", those that look like
 * spam (`other`), then "Hidden tokens (n)", those the member hid (`hidden`, and the relayer's USDC
 * where `hide` names it), their rows as the list's; once the tokens are `read`, those of `hide` it
 * holds none of that the app names without a read (lib/hidden-tokens.ts, namedTokens) follow at 0,
 * so a token hidden from a row at 0 keeps its row to "Show this token". `hide`: every token the
 * member hid on this account, held or not: out of the list and of the rows at 0. The list's
 * data-wei and data-usdc are the network Home acts on. `mark`: Home's count of each row's amount and
 * value changing as they show (Marker), so a figure that changed is marked. */
export function TokenList(props: Holdings & { safe: Address; read: boolean; quotes?: Quotes | null; others?: Holdings[]; mark?: Marker }) {
  const q = props.quotes ?? null
  const nets: Holdings[] = [props, ...(props.others ?? [])]
  const usdcHidden = (n: Holdings) => !!n.usdc && !!n.usdcToken && isIn(n.hide ?? [], n.usdcToken)
  const usdcShown = (n: Holdings) => !!n.usdc && !!n.usdcToken && !usdcHidden(n)
  const hiddenOn = (n: Holdings): Held[] => {
    const held: Held[] = [...(usdcHidden(n) ? [{ token: n.usdcToken!, symbol: 'USDC', decimals: 6, balance: n.usdc! }] : []), ...(n.hidden ?? [])]
    const atZero = props.read
      ? namedTokens(n.chain, n.usdcToken)
          .filter((t) => isIn(n.hide ?? [], t.token) && !isIn(held.map((h) => h.token), t.token))
          .map((t) => ({ ...t, balance: 0n }))
      : []
    return [...held, ...atZero]
  }
  const empty = props.read && nets.every((n) => n.eth === 0n && !usdcShown(n) && !n.held.length)
  const shown = nets.reduce((n, h) => n + (h.chain === props.chain || h.eth > 0n ? 1 : 0) + (usdcShown(h) ? 1 : 0) + h.held.length, 0)
  // what a row shows of the token's price: its value now and its change
  const priced = (chain: number, token: Address | null, symbol: string, decimals: number, balance: bigint) => {
    const p = q ? { usd: usdOf(chain, { token, symbol, decimals, balance }, q), change: dayChangeOf(chain, token, q) } : {}
    const m = props.mark
    const at = `${chain}:${token ?? 'eth'}`
    return m ? { ...p, marks: { amount: m(`${at}:amount`, rowUnits(balance, decimals)), value: p.usd != null ? m(`${at}:value`, usdText(p.usd)) : 0 } } : p
  }
  const page = (chain: number, token: Address | null) => `#${tokenPage(props.chain, props.safe, token, chain)}`
  const row = (chain: number, h: Held, testid: string) => (
    <TokenRow key={`${chain}:${h.token}`} chain={chain} symbol={h.symbol} logo={tokenLogo(chain, h.token)} href={page(chain, h.token)} testid={testid} token={h.token} {...priced(chain, h.token, h.symbol, h.decimals, h.balance)}>
      <RowAmount value={h.balance} decimals={h.decimals} unit={h.symbol} title={TEXTS.heldTitle(exactUnits(h.balance, h.decimals), h.symbol, h.token)} />
    </TokenRow>
  )
  const fold = (name: string, held: { chain: number; h: Held }[], testid: string, rowid: string) =>
    !!held.length && (
      <details class="disclosure" data-testid={testid} data-n={held.length}>
        <summary class="disclosure__summary">{TEXTS.fold(name, held.length)}</summary>
        <div class="disclosure__body">
          <ul class="list token-list" aria-label={name}>
            {held.map(({ chain, h }) => row(chain, h, rowid))}
          </ul>
        </div>
      </details>
    )
  const acting = props.chain
  return (
    <>
      <ul class="list token-list" aria-label="Tokens" data-testid="safe-balance" data-wei={props.eth.toString()} data-usdc={props.usdc?.toString()}>
        {nets.map((n) => (
          <Fragment key={n.chain}>
            {(n.chain === acting || n.eth > 0n) && (
              <TokenRow chain={n.chain} symbol="ETH" logo={tokenLogo(n.chain, null)} href={page(n.chain, null)} {...priced(n.chain, null, 'ETH', 18, n.eth)}>
                <RowAmount value={n.eth} decimals={18} unit="ETH" testid={n.chain === acting ? 'held-eth' : undefined} />
              </TokenRow>
            )}
            {usdcShown(n) && (
              <TokenRow chain={n.chain} symbol="USDC" logo={tokenLogo(n.chain, n.usdcToken)} href={page(n.chain, n.usdcToken)} {...priced(n.chain, n.usdcToken, 'USDC', 6, n.usdc!)}>
                <RowAmount value={n.usdc!} decimals={6} unit="USDC" testid={n.chain === acting ? 'held-usdc' : undefined} />
              </TokenRow>
            )}
            {n.held.map((h) => row(n.chain, h, 'held-token'))}
          </Fragment>
        ))}
        {!props.read && <RowPlaces n={Math.max(0, ROWS_HELD - shown)} />}
        {empty &&
          emptyRows(acting, props.usdcToken)
            .filter((t) => !isIn(props.hide ?? [], t.token))
            .map((t) => (
              <TokenRow key={t.token} chain={acting} symbol={t.symbol} logo={tokenLogo(acting, t.token)} href={page(acting, t.token)} testid="token-zero" token={t.token} {...priced(acting, t.token, t.symbol, t.decimals, 0n)}>
                <RowAmount value={0n} decimals={t.decimals} unit={t.symbol} />
              </TokenRow>
            ))}
      </ul>
      {fold(
        TEXTS.otherTokens,
        nets.flatMap((n) => (n.other ?? []).map((h) => ({ chain: n.chain, h }))),
        'tokens-other',
        'other-token',
      )}
      {fold(
        TEXTS.hiddenTokens,
        nets.flatMap((n) => hiddenOn(n).map((h) => ({ chain: n.chain, h }))),
        'tokens-hidden',
        'hidden-token',
      )}
    </>
  )
}

/** How often the figure shown under `key` changed while it showed, given its words now (`text`): 0
 * where it never did, so it isn't marked (design/components.css, 50 and 59: .mark-updated, once
 * as it changes). Home keeps the count (screens/safe-home.tsx). */
export type Marker = (key: string, text: string) => number

/** `children` under the amber marker (.mark-updated) where `n` counts a change, a new one with each,
 * so it plays once each time; as they are where none. */
export const marked = (n: number | undefined, children: ComponentChildren) =>
  n ? (
    <span class="mark-updated" key={n} data-testid="mark-updated">
      {children}
    </span>
  ) : (
    children
  )

/** Home's token rows while the account's tokens are read (design/components.css, 59): three rows in
 * the list's place, each a token row's own markup with a placeholder in each of its slots, the
 * logo's a disc, so the rows read land where they stand; opening nothing, and hidden from a screen
 * reader, as the poster's status says "Reading…". */
export function TokenRowsReading() {
  return (
    <ul class="list token-list" aria-hidden="true" data-testid="tokens-reading">
      <RowPlaces n={ROWS_HELD} />
    </ul>
  )
}

/** The rows' places Home holds while its tokens are read. */
const ROWS_HELD = 3

/** `n` token rows not read yet (TokenRowsReading); under the rows read so far, those still to come. */
function RowPlaces(props: { n: number }) {
  return (
    <>
      {Array.from({ length: props.n }, (_, i) => (
        <li key={`place-${i}`} aria-hidden="true" data-testid="row-place">
          <span class="list-row token-row">
            <span class="token-row__art">
              <span class="placeholder placeholder--disc" />
            </span>
            <span class="list-row__main">
              <span class="list-row__title">
                <span class="placeholder" />
              </span>
              <span class="list-row__meta">
                <span class="placeholder placeholder--muted" />
              </span>
            </span>
            <span class="token-row__side">
              <span class="token-row__amount">
                <span class="placeholder" />
              </span>
              <span class="token-row__value">
                <span class="placeholder placeholder--muted" />
              </span>
            </span>
          </span>
        </li>
      ))}
    </>
  )
}

/** The rows a network's holdings show apart (HeldApart), as Home's list shows them: its ETH where it
 * holds some, the relayer's USDC unless hidden, then the tokens in its list; none hidden, none that
 * looks like spam. */
function apartRows(n: Holdings): { token: Address | null; symbol: string; decimals: number; balance: bigint }[] {
  return [
    ...(n.eth > 0n ? [{ token: null, symbol: 'ETH', decimals: 18, balance: n.eth }] : []),
    ...(n.usdc && n.usdcToken && !isIn(n.hide ?? [], n.usdcToken) ? [{ token: n.usdcToken, symbol: 'USDC', decimals: 6, balance: n.usdc }] : []),
    ...n.held,
  ]
}

/** Whether `n` holds something HeldApart lists. */
export const holdsApart = (n: Holdings): boolean => apartRows(n).length > 0

/** What a team Safe's address holds on networks where no Safe stands (`apart`; #200,
 * lib/account-networks.ts, byStanding; design/components.css, 49), after Home's tokens: a heading
 * that says it isn't in the balance, the rows as Home's, each its network's logo on the token's and
 * its value where it has a price, but opening nothing, as nothing can act there; then one note
 * naming those networks. Nothing where it holds nothing there. */
export function HeldApart(props: { apart: Holdings[]; quotes?: Quotes | null }) {
  const q = props.quotes ?? null
  const rows = props.apart.flatMap((n) => apartRows(n).map((h) => ({ chain: n.chain, h })))
  if (!rows.length) return null
  return (
    <section class="held-apart" aria-labelledby="held-apart-head" data-testid="held-apart">
      <h2 class="held-apart__head" id="held-apart-head">
        {TEXTS.apartHead}
      </h2>
      <ul class="list token-list">
        {rows.map(({ chain, h }) => (
          <TokenRow key={`${chain}:${h.token}`} chain={chain} symbol={h.symbol} logo={tokenLogo(chain, h.token)} testid="held-apart-token" token={h.token ?? undefined} {...(q ? { usd: usdOf(chain, h, q), change: dayChangeOf(chain, h.token, q) } : {})}>
            <RowAmount value={h.balance} decimals={h.decimals} unit={h.symbol} title={h.token ? TEXTS.heldTitle(exactUnits(h.balance, h.decimals), h.symbol, h.token) : undefined} />
          </TokenRow>
        ))}
      </ul>
      <p class="held-apart__note">{TEXTS.apart(namesOf([...new Set(rows.map((r) => r.chain))], 'or'))}</p>
    </section>
  )
}

/** An amount in a row (lib/amounts.ts, rowUnits): rounded down (`how`: up, for what left, in
 * Activity), at most six decimals, and below 0.000001 "< 0.000001", so it keeps beside its symbol
 * in the 320 px side panel; exact in its title (`title`: in place of the exact amount alone) and
 * data-value, and below 0.000001 a screen reader reads the exact amount in its place, as on the
 * posters (#202). */
export function RowAmount(props: { value: bigint; decimals: number; unit: string; how?: 'down' | 'up'; testid?: string; title?: string }) {
  const text = `${rowUnits(props.value, props.decimals, props.how)} ${props.unit}`
  const a = amountAttrs(props.value, props.decimals, props.unit)
  return (
    <span data-testid={props.testid} {...a} title={props.title ?? a.title}>
      {text.startsWith('<') ? (
        <>
          <span aria-hidden="true">{text}</span>
          <span class="sr-only">{a.title}</span>
        </>
      ) : (
        text
      )}
    </span>
  )
}

/** A token's mark: its logo (lib/token-logos.ts; one with no coin of its own on a disc), or else
 * its letter on a ruled disc, so that Send stays the home's one bright thing. In a token row, and
 * on the token's page. */
export function TokenMark(props: { symbol: string; logo: { src: string; disc: boolean } | null; danger?: boolean }) {
  return props.logo ? (
    <img class={props.logo.disc ? 'token-row__logo token-row__logo--disc' : 'token-row__logo'} src={props.logo.src} width={props.logo.disc ? 48 : 64} height={props.logo.disc ? 48 : 64} alt="" />
  ) : (
    <span class={`token-row__mark${props.danger ? ' token-row__mark--danger' : ''}`} aria-hidden="true">
      {[...props.symbol][0] ?? '?'}
    </span>
  )
}

/** A token's row: its mark (TokenMark), its symbol, its amount, the whole row one link to the token's
 * page (`href`; none: the row opens nothing, as where no Safe stands to act, HeldApart), with no tip
 * (Max, 14 Dec: the contract is on the page). `usd`: its value in
 * dollars, under its amount; `change`: its price's change over 24 hours, under its symbol; each
 * left out where it has none. `chain`: the network it is held on (design/components.css, 49; Max,
 * Q121: "as the icon on the token is already giving enough info"): the network's logo on the
 * token's (.token-row__art, .token-row__net), its name in the logo's tip and said for a screen
 * reader after the symbol, never written under it. Home's rows and Send's list alike. */
export function TokenRow(props: { symbol: string; logo: { src: string; disc: boolean } | null; href?: string; children: ComponentChildren; testid?: string; token?: Address; usd?: number | null; change?: number | null; chain?: number; marks?: { amount: number; value: number } }) {
  const change = props.change != null && <Change pct={props.change} class="list-row__meta" testid="token-change" />
  const inner = (
    <>
      {props.chain === undefined ? (
        <TokenMark symbol={props.symbol} logo={props.logo} />
      ) : (
        <span class="token-row__art">
          <TokenMark symbol={props.symbol} logo={props.logo} />
          <NetworkMark chain={props.chain} class="token-row__net" />
        </span>
      )}
      <span class="list-row__main">
        <span class="list-row__title">{props.symbol}</span>
        {props.chain !== undefined && (
          <span class="sr-only" data-testid="row-network">
            {shownName(props.chain)}
          </span>
        )}
        {change}
      </span>
      <span class="token-row__side">
        <span class="token-row__amount">{marked(props.marks?.amount, props.children)}</span>
        {props.usd != null && (
          <span class="token-row__value" data-testid="token-value" data-usd={props.usd.toFixed(2)}>
            {marked(props.marks?.value, `$${usdText(props.usd)}`)}
          </span>
        )}
      </span>
    </>
  )
  return (
    <li data-testid={props.testid} data-token={props.token} data-chain={props.chain}>
      {props.href ? (
        <a class="list-row list-row--link token-row" href={props.href} data-testid="token-row">
          {inner}
        </a>
      ) : (
        <div class="list-row token-row" data-testid="token-row">
          {inner}
        </div>
      )}
    </li>
  )
}

/** A change over 24 hours in % (lib/prices.ts, changeText): "+1.24%", in the muted line it stands
 * in (`class`, or its parent's), after a small mark up or down in its colour; none where it rounds
 * to 0. `after`: the words after it. */
export function Change(props: { pct: number; class?: string; testid: string; after?: string }) {
  const c = changeText(props.pct)
  return (
    <span class={props.class} data-testid={props.testid} data-sign={c.sign ?? 'none'}>
      {c.sign && (
        <>
          <svg width="0.5em" height="0.5em" viewBox="0 0 10 10" aria-hidden="true" focusable="false">
            <path d={c.sign === 'up' ? 'M5 1 9.5 9h-9z' : 'M5 9 .5 1h9z'} fill="currentColor" />
          </svg>
          {'\u2009'}
        </>
      )}
      {c.text}
      {props.after}
    </span>
  )
}

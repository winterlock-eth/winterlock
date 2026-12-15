// A Safe's owners and threshold (#40): who they are, and changing them as a transaction of the
// Safe like a transfer (quoted by the relayer, signed with a one-time key; sent at once in a 1-of-1
// Safe, proposed otherwise). A change's checks (lib/owners.ts) also show on a proposal made
// elsewhere, in Safe's app say, before this browser confirms it. Above the list, the Safe check
// (safe-check.tsx) says whether the signers are quantum-protected; where this browser can sign, its
// way forward starts the change here: replacing a key, or raising the threshold.

import { useEffect, useState } from 'preact/hooks'
import { type Address, type Hex, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type AdminSafeView, type Quoted, type Sent, adminProposeTx, adminSafeView, adminSendTx, handInDirect, quoteCall } from '../lib/admin-flows'
import { ctxFor, safeCallFails, safeState, short } from '../lib/chain'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { parseAddress } from '../lib/flows'
import { type OwnerChange, decodeOwnerChange, ownerChangeData } from '../lib/owner-calls'
import { type OwnerChangeView, type OwnerKind, explainOwnerChange, kindText, ownerKinds } from '../lib/owners'
import { shortAddress } from '../lib/wallet-view'
import { type SafeSigners, signsHashBased } from '../lib/safe-check'
import { AddrPic, ErrorLine, HASH_WORDS, Panel, Progress, Screen, ShortAddr, Term, go, useAction } from '../ui'
import { LastKeyGate } from './last-key'
import { Describe, SigningNote, TxDetails, useChainOffer } from './safe-shared'
import { SentResult } from './send'
import { type CheckActions, SafeCheck } from './safe-check'
import { OwnerAddress } from './setup'

/** A change's owners and threshold after it, what each owner is, and what to look out for. */
export function OwnerChangeFacts(props: { view: OwnerChangeView }) {
  const v = props.view
  const isNew = (o: Address) => !v.before.owners.some((b) => isAddressEqual(b, o))
  return (
    <div data-testid="owner-change" data-fails={v.fails ? 'yes' : 'no'}>
      {v.fails && (
        <p class="error" data-testid="owner-change-fails">
          As things stand, the Safe would refuse it: {v.fails}.
        </p>
      )}
      {v.after && (
        <>
          <p data-testid="owner-change-after" data-threshold={v.after.threshold} data-owners={v.after.owners.length}>
            After it, <strong>{v.after.threshold}</strong> of {v.after.owners.length} signer{v.after.owners.length === 1 ? '' : 's'} must sign each transaction:
          </p>
          <ul class="list t-small">
            {v.after.owners.map((o) => {
              const kind = v.kinds.get(o.toLowerCase())
              // the cue only for the member's own signer: for another Winterlock signer, the verifier it
              // names isn't checked here (the Safe check's "can't tell")
              const own = kind === 'you'
              return (
                <li key={o} class="list-row" data-testid="after-owner" data-kind={kind}>
                  <AddrPic address={o} hash={own} />
                  {/* the address over what it is, one item (design/components.css, 11) */}
                  <span class="list-row__main list-row__main--tight">
                    <code>{o}</code>
                    {own && <span class="sr-only">, {HASH_WORDS}</span>}
                    <span>
                      {kindText[kind ?? 'no-code']} {isNew(o) && <span class="state-mark state-mark--chip state-mark--pending">new</span>}
                    </span>
                  </span>
                </li>
              )
            })}
          </ul>
        </>
      )}
      {v.warnings.length > 0 && (
        <ul class="warnings t-small" data-testid="owner-change-warnings">
          {v.warnings.map((w) => (
            <li key={w}>{w}</li>
          ))}
        </ul>
      )}
    </div>
  )
}

/** The checks of a proposed change, read from the chain now (the transaction screen). */
export function OwnerChangeChecks(props: { chain: number; safe: Address; change: OwnerChange }) {
  const app = useApp()
  const [view, setView] = useState<OwnerChangeView | null>(null)
  const [error, setError] = useState<string | null>(null)
  useEffect(() => {
    ;(async () => {
      try {
        const ctx = await ctxFor(app.env.db, props.chain)
        const st = await safeState(ctx, props.safe)
        setView(await explainOwnerChange(ctx, app.env.core, props.safe, st, props.change, getAddress(app.adminDevice!.owner)))
      } catch (e) {
        setError(short(e))
      }
    })()
  }, [])
  if (error) return <p class="error t-small">{error}</p>
  return view ? <OwnerChangeFacts view={view} /> : <p class="t-muted t-small">Reading the Safe’s signers…</p>
}

/** `swap`: replacing `owner`, one of `among`, with another signer, as the Safe check asks. */
export type Form = { kind: 'add' } | { kind: 'remove'; owner: Address } | { kind: 'swap'; owner: Address; among: Address[] } | { kind: 'threshold' }

/** The Safe check's way forward as the forms it opens here: replacing a signer, raising the
 * threshold (`to`, the threshold the form starts at). */
export const checkActions = (open: (f: Form, to?: number) => void): CheckActions => ({ replace: (owner, among) => open({ kind: 'swap', owner, among }), raise: (to) => open({ kind: 'threshold' }, to) })

/** The call a filled form makes: `owners` the Safe's, `parsed` the new signer's address where the
 * form asks for one. */
export function formCall(owners: Address[], f: Form, parsed: Address | null, threshold: number): Hex {
  if (f.kind === 'add' || f.kind === 'swap') {
    if (!parsed) throw new Error('That isn’t an address.')
    return f.kind === 'add' ? ownerChangeData(owners, { kind: 'add', owner: parsed, threshold }) : ownerChangeData(owners, { kind: 'swap', oldOwner: f.owner, newOwner: parsed })
  }
  if (f.kind === 'remove') return ownerChangeData(owners, { kind: 'remove', owner: f.owner, threshold })
  return ownerChangeData(owners, { kind: 'threshold', threshold })
}

/** Whether the form goes on to its review: a new signer's address given and compared, read back
 * by the new signer; a threshold that changes. `current`: the Safe's threshold. */
export function canReview(f: Form, parsed: Address | null, compared: boolean, threshold: number, current: number): boolean {
  if (f.kind === 'add' || f.kind === 'swap') return !!parsed && compared
  return f.kind !== 'threshold' || threshold !== current
}

// A quote belongs to one checked change. Leaving its review also discards its transaction.
type OwnerReview = { view: OwnerChangeView; fails: string | null; data: Hex; quoted?: Quoted }

export function OwnersScreen(props: { chain: number; safe: Address }) {
  const app = useApp()
  const admin = app.adminDevice!
  const device = admin.txDevice === 'phone' ? 'Your phone' : 'This browser'
  const me = getAddress(admin.owner)
  const c = chainById(props.chain)
  const offer = useChainOffer(props.chain)
  const [av, setAv] = useState<AdminSafeView | null>(null)
  const [kinds, setKinds] = useState<Map<string, OwnerKind> | null>(null)
  /** the Safe check's reading above the list: which signers sign with hash-based keys */
  const [checked, setChecked] = useState<SafeSigners | null>(null)
  const [loadError, setLoadError] = useState<string | null>(null)
  const [k, setK] = useState(0)
  const [form, setForm] = useState<Form | null>(null)
  const [address, setAddress] = useState('')
  const [compared, setCompared] = useState(false)
  const [threshold, setThreshold] = useState(1)
  const [review, setReview] = useState<OwnerReview | null>(null)
  const quoted = review?.quoted
  const [sent, setSent] = useState<Sent | null>(null)
  const [done, setDone] = useState<{ text: string; hash: string } | null>(null)
  const act = useAction()

  useEffect(() => {
    let live = true
    ;(async () => {
      try {
        const v = await adminSafeView(app.env, admin, props.chain, props.safe)
        const ks = v.toCreate ? new Map<string, OwnerKind>() : await ownerKinds(await ctxFor(app.env.db, props.chain), app.env.core, v.state.owners, me)
        if (!live) return
        setAv(v)
        setKinds(ks)
      } catch (e) {
        if (live) setLoadError(short(e))
      }
    })()
    return () => {
      live = false
    }
  }, [k])

  const st = av?.state
  const canSign = !!av && !av.toCreate && av.isOwner && !av.problem && !!av.tree
  const solo = st?.threshold === 1
  let parsed: Address | null = null
  try {
    parsed = address.trim() ? parseAddress(address) : null
  } catch {
    parsed = null
  }

  /** `to`: the threshold the form starts at, where the Safe check names one. */
  function open(f: Form, to?: number) {
    act.setError(null)
    setForm(f)
    setAddress('')
    setCompared(false)
    const n = st!.owners.length
    setThreshold(to ?? (f.kind === 'remove' ? Math.min(st!.threshold, n - 1) : st!.threshold))
  }

  /** The change as a call, its checks, the Safe's call simulated, and the relayer's quote. */
  async function toReview(e: Event) {
    e.preventDefault()
    if (act.busy || !form || !st || !canReview(form, parsed, compared, threshold, st.threshold)) return
    const f = form
    await act.run(async (step) => {
      const data = formCall(st.owners, f, parsed, threshold)
      const change = decodeOwnerChange(data)!
      step('Checking the change against the chain')
      const ctx = await ctxFor(app.env.db, props.chain)
      const view = await explainOwnerChange(ctx, app.env.core, props.safe, st, change, me)
      const call = { to: props.safe, value: 0n, data }
      const fails = view.fails ? null : await safeCallFails(ctx, props.safe, call)
      const checked = { view, fails, data }
      setReview(checked)
      if (view.fails || fails) return
      step('Asking the relayer for its quote')
      await quoteFor(checked)
    })
  }

  async function quoteFor(target: OwnerReview) {
    const quote = await quoteCall(app.env, props.chain, props.safe, { to: props.safe, value: 0n, data: target.data })
    // A reply arriving after Change must never attach to a later review.
    setReview((current) => current === target ? { ...target, quoted: quote } : current)
  }

  /** The quote again: refused while a setup of this Safe is still on its way, say. */
  async function requote() {
    if (!review || review.view.fails || review.fails || quoted || act.busy) return
    await act.run((step) => {
      step('Asking the relayer for its quote')
      return quoteFor(review)
    })
  }

  async function signAndSend() {
    if (!quoted || act.busy) return
    const r = await act.run((step, signal) => adminSendTx(app.env, admin, props.chain, props.safe, quoted.tx, step, signal))
    if (r) setSent(r)
  }
  async function handInAgain() {
    const v = await act.run((step, signal) => handInDirect(app.env, sent!.hash, step, signal))
    if (v) setSent({ ...sent!, relay: v, handInError: undefined })
  }
  async function propose() {
    if (!quoted || act.busy) return
    const r = await act.run((step) => adminProposeTx(app.env, admin, props.chain, props.safe, quoted.tx, step))
    if (r) setDone({ text: `Proposed at nonce ${r.nonce} and signed with your ${r.slot === 0 ? 'first' : 'second'} one-time key for it. ${r.note ?? 'The other signers confirm it in this app or in Safe’s app.'}`, hash: r.hash })
  }
  function back() {
    setForm(null)
    setReview(null)
    setSent(null)
    setDone(null)
    setK(k + 1)
  }

  const n = st?.owners.length ?? 0
  /** a signer the address picture marks as signing with hash-based keys: as the check read it, and
   * until it has, the member's own Winterlock signer */
  const hashed = (o: Address) => (checked ? checked.signers.some((s) => isAddressEqual(s.address, o) && signsHashBased(s)) : isAddressEqual(o, me))
  const options = (from: number, to: number) => Array.from({ length: Math.max(0, to - from + 1) }, (_, i) => from + i)
  return (
    <Screen title="Signers and threshold" back={`/safe/${props.chain}/${props.safe}`} testid="owners">
      {loadError && <p class="error">{loadError}</p>}
      {!av && !loadError && <p class="t-muted">Reading the Safe…</p>}
      {av?.toCreate && (
        <Panel tone="warn" testid="owners-to-create">
          {offer?.freeSetups ? (
            <p data-testid="owners-create-free">
              Your Winterlock Wallet isn’t on {c.name} yet: create it on{' '}
              <a href={`#/safe/${props.chain}/${props.safe}`} data-testid="go-create">
                its screen
              </a>
              , for free. Add signers after that.
            </p>
          ) : (
            <p>Your Winterlock Wallet isn’t on {c.name} yet: your first transfer creates it. Add signers after that.</p>
          )}
        </Panel>
      )}
      {!av?.toCreate && !form && !review && (
        <SafeCheck
          key={k}
          chain={props.chain}
          safe={props.safe}
          you={me}
          act={canSign ? checkActions(open) : undefined}
          onRead={setChecked}
        />
      )}
      {st && kinds && !av?.toCreate && !review && (
        <Panel title={`${st.threshold} of ${n} signer${n === 1 ? '' : 's'} must sign`} testid="owners-list">
          <ul class="list t-small">
            {st.owners.map((o, i) => (
              <li key={o} class="list-row" data-testid={`owner-${i}`} data-kind={kinds.get(o.toLowerCase())}>
                <AddrPic address={o} hash={hashed(o)} />
                {/* the picture, the address over what it is (one item: components.css, 11), and Remove
                    at the row's end, each centred on the row (components.css, a list row led by a picture) */}
                <span class="list-row__main list-row__main--tight">
                  <ShortAddr value={o} />
                  {hashed(o) && <span class="sr-only">, {HASH_WORDS}</span>}
                  <span class="list-row__meta">
                    {kinds.get(o.toLowerCase()) === 'no-code' ? <Term tip={kindText['no-code']}>an ordinary account</Term> : kindText[kinds.get(o.toLowerCase()) ?? 'no-code']}
                  </span>
                </span>
                {canSign && n > 1 && !form && (
                  <span class="list-row__side">
                    <button type="button" class="btn btn--secondary" data-testid={`remove-owner-${i}`} onClick={() => open({ kind: 'remove', owner: o })}>
                      Remove
                    </button>
                  </span>
                )}
              </li>
            ))}
          </ul>
          {!canSign && av && (
            <p class="t-muted t-small" data-testid="owners-cant-sign">
              {av.problem ?? (av.isOwner ? `${device} has no key tree for this Safe yet. Join it first.` : 'Your Winterlock signer isn’t a signer of this Safe.')} Changes need {device.toLowerCase()}’s signature.
            </p>
          )}
          {canSign && !form && (
            <div class="actions row">
              <button class="btn btn--secondary" type="button" data-testid="add-owner" onClick={() => open({ kind: 'add' })}>
                Add a signer
              </button>
              {n > 1 && (
                <button type="button" class="btn btn--secondary" data-testid="change-threshold" onClick={() => open({ kind: 'threshold' })}>
                  Change the threshold
                </button>
              )}
            </div>
          )}
        </Panel>
      )}
      {st && form && !review && (
        <form class="panel" onSubmit={toReview} data-testid="owner-form">
          {form.kind === 'swap' &&
            (form.among.length > 1 ? (
              <>
                <label>
                  The signer to replace
                  <select class="input" data-testid="swap-owner" value={form.owner} disabled={act.busy} onChange={(e) => {
                    setForm({ ...form, owner: (e.target as HTMLSelectElement).value as Address })
                    setCompared(false)
                  }}>
                    {form.among.map((o) => (
                      <option key={o} value={o}>
                        {shortAddress(o)}
                      </option>
                    ))}
                  </select>
                </label>
                {/* the chosen signer whole, as with one to choose from */}
                <OwnerAddress address={form.owner} testid="swap-owner-address" />
              </>
            ) : (
              <>
                <p>Replace this signer:</p>
                <OwnerAddress address={form.owner} testid="swap-owner-address" />
              </>
            ))}
          {(form.kind === 'add' || form.kind === 'swap') && (
            <>
              <label>
                The new signer’s address: their Winterlock signer, which their setup showed them
                <input class="input" data-testid="owner-input" autocomplete="off" spellcheck={false} value={address} disabled={act.busy} placeholder="0x…" onInput={(e) => {
                  setAddress((e.target as HTMLInputElement).value)
                  setCompared(false)
                }} />
              </label>
              {parsed && (
                <>
                  <OwnerAddress address={parsed} testid="new-owner-address" />
                  <label class="check">
                    <input type="checkbox" data-testid="owner-compared" disabled={act.busy} checked={compared} onChange={(e) => setCompared((e.target as HTMLInputElement).checked)} />
                    The new signer read me the first and last 8 characters their setup showed them, and they are the bold ones above.
                  </label>
                </>
              )}
            </>
          )}
          {form.kind === 'remove' && (
            <>
              <p>Remove this signer:</p>
              <OwnerAddress address={form.owner} testid="remove-owner-address" />
            </>
          )}
          {form.kind !== 'swap' && (
            <label>
              Signers who must sign each transaction, {form.kind === 'threshold' ? 'from now on' : 'after it'}
              <select class="input" data-testid="threshold-input" disabled={act.busy} value={threshold} onChange={(e) => setThreshold(Number((e.target as HTMLSelectElement).value))}>
                {options(1, form.kind === 'add' ? n + 1 : form.kind === 'remove' ? n - 1 : n).map((t) => (
                  <option key={t} value={t}>
                    {t} of {form.kind === 'add' ? n + 1 : form.kind === 'remove' ? n - 1 : n}
                  </option>
                ))}
              </select>
            </label>
          )}
          <ErrorLine error={act.error} />
          {act.busy ? (
            <Progress step={act.step} started={act.started} />
          ) : (
            <div class="actions row">
              <button class="btn btn--primary"
                type="submit"
                data-testid="owner-review"
                disabled={!canReview(form, parsed, compared, threshold, st.threshold)}
              >
                Review
              </button>
              <button type="button" class="btn btn--secondary" onClick={() => setForm(null)}>
                Cancel
              </button>
            </div>
          )}
        </form>
      )}
      {review && (
        <Panel title="Check before you sign" testid="owner-review-panel">
          <Describe d={{ kind: 'owners', change: review.view.change }} tokens={{}} safe={props.safe} lead />
          <OwnerChangeFacts view={review.view} />
          {review.fails && (
            <p class="error" data-testid="call-fails">
              Sent now, the Safe’s call would fail ({review.fails}).
            </p>
          )}
          {quoted && (
            <p data-testid="relayer-cost" data-nonce={String(quoted.tx.nonce)}>
              The Safe pays the relayer at most <strong {...quoted.mostAttrs}>{quoted.most}</strong> for sending it{quoted.debt ? `, including ${quoted.debt} for setups it paid for` : ''}.
            </p>
          )}
          {/* the nonce in Details, as on a site's request (#79) */}
          {quoted && <TxDetails nonce={quoted.tx.nonce} />}
          {quoted && <SigningNote solo={solo} />}
          <ErrorLine error={act.error} />
          {sent ? (
            <SentResult sent={sent} explorer={c.explorer} busy={act.busy} onAgain={handInAgain} back={back} wallet={isSoloSafe(props.safe, me)} />
          ) : done ? (
            <>
              <p class="okline" data-testid="done" data-hash={done.hash}>
                {done.text}
              </p>
              <button class="btn btn--primary" type="button" onClick={() => go(`/safe/${props.chain}/${props.safe}/tx/${done.hash}`)}>
                See it
              </button>
            </>
          ) : act.busy ? (
            <Progress step={act.step} started={act.started} />
          ) : (
            <div class="actions row">
              {!quoted && !review.view.fails && !review.fails && (
                <button class="btn btn--primary" type="button" data-testid="quote-again" onClick={requote}>
                  Ask for the quote again
                </button>
              )}
              {quoted && (
                <LastKeyGate chain={props.chain} safe={props.safe} nonce={Number(quoted.tx.nonce)} hash={quoted.quote.safeTxHash} label={solo ? 'Hold to sign and send' : 'Hold to sign and propose'} onDone={solo ? signAndSend : propose}>
                {solo ? (
                  <button class="btn btn--primary" type="button" data-testid="sign-send" onClick={signAndSend}>
                    Sign and send
                  </button>
                ) : (
                  <button class="btn btn--primary" type="button" data-testid="sign-propose" onClick={propose}>
                    Sign and propose
                  </button>
                )}
                </LastKeyGate>
              )}
              <button type="button" class="btn btn--secondary" onClick={() => setReview(null)}>
                Change
              </button>
            </div>
          )}
          {(sent || done) && (
            <p>
              <button type="button" class="btn btn--secondary" data-testid="owners-back" onClick={back}>
                Back to the signers
              </button>
            </p>
          )}
        </Panel>
      )}
    </Screen>
  )
}

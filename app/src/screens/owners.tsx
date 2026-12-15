import { type SafeView, safeView } from '../lib/safe-view'
// A Safe's owners and threshold (#40): who they are, and changing them as a transaction of the
// Safe like a transfer (quoted by the relayer, signed with a one-time key; sent at once in a 1-of-1
// Safe, proposed otherwise). A change's checks (lib/owners.ts) also show on a proposal made
// elsewhere, in Safe's app say, before this browser confirms it. Above the list, the Safe check
// (safe-check.tsx) says whether the signers are quantum-protected; where this browser can sign, its
// way forward starts the change here: replacing a key, or raising the threshold.

import { useEffect, useState } from 'preact/hooks'
import { type Address, type Hex, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { ctxFor, safeState, short } from '../lib/chain'
import { type OwnerChange, ownerChangeData } from '../lib/owner-calls'
import { type OwnerChangeView, explainOwnerChange, kindText } from '../lib/owners'
import { Screen } from '../ui'
import { type CheckActions } from './safe-check'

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
            {v.after.owners.map((o) => (
              <li key={o} class="list-row" data-testid="after-owner" data-kind={v.kinds.get(o.toLowerCase())}>
                <code>{o}</code>
                <span>
                  {kindText[v.kinds.get(o.toLowerCase()) ?? 'no-code']} {isNew(o) && <span class="state-mark state-mark--chip state-mark--pending">new</span>}
                </span>
              </li>
            ))}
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
        setView(await explainOwnerChange(ctx, app.env.core, props.safe, st, props.change, getAddress(app.safeAccount!.owner)))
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

export function OwnersScreen(props: { chain: number; safe: Address }) {
  const { env, safeAccount } = useApp()
  const [view, setView] = useState<SafeView>()
  const [error, setError] = useState<string>()
  useEffect(() => {
    if (safeAccount) safeView(env, safeAccount, props.chain, props.safe).then(setView, e => setError(short(e)))
  }, [props.chain, props.safe])
  return (
    <Screen title="Safe signers" back={`/safe/${props.chain}/${props.safe}`}>
      {error && <p class="error">{error}</p>}
      {view && <p>{view.state.threshold} of {view.state.owners.length} signatures required.</p>}
      {view?.state.owners.map(owner => <p key={owner}><code>{owner}</code></p>)}
    </Screen>
  )
}

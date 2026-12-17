import { type SafeView, safeView } from '../lib/safe-view'
// Inspect a Safe and review proposed changes to its signers and threshold.

import { useEffect, useState } from 'preact/hooks'
import { type Address, type Hex, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { ctxFor, safeState, short } from '../lib/chain'
import { type OwnerChange, ownerChangeData } from '../lib/owner-calls'
import { type OwnerChangeView, explainOwnerChange, kindText } from '../lib/owners'
import { AddrPic, Glyph, HASH_WORDS, Screen, ShortAddr } from '../ui'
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
            {v.after.owners.map((o) => {
              const kind = v.kinds.get(o.toLowerCase())
              return (
                <li key={o} class="list-row" data-testid="after-owner" data-kind={kind}>
                  <AddrPic address={o} />
                  {/* the address over what it is, one item (design/components.css, 11) */}
                  <span class="list-row__main list-row__main--tight">
                    <code>{o}</code>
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

/** A shared Safe's signers in a look for the play page (Q235): what each signer is, in words, a
 * label and never a check, so no ✓, amber or # on another person's signer. A: a muted line under
 * the name and short address; B: the Safe check's bands (design/components.css, 37). `signers`:
 * stand-ins by lower-case address until the wallet reads them (S4); `yours`, your own verified
 * Winterlock signer, whose picture keeps its #. */
export interface OwnersLook {
  look: 'a' | 'b'
  signers: Record<string, { name?: string; kind: 'winterlock' | 'key' | 'contract'; yours?: boolean }>
}

const KIND_WORDS = { winterlock: 'Winterlock signer', key: 'Key', contract: 'Contract' }
const KIND_GLYPH = { protected: 'state-yes', pending: 'state-part', unknown: 'state-unknown' } as const

/** B's band: amber with ✓ for your own alone; else the check's colours for what it can't verify,
 * another Winterlock signer or a contract dashed, a key violet. */
const kindState = (s: OwnersLook['signers'][string]) => (s.yours ? 'protected' : s.kind === 'key' ? 'pending' : 'unknown')

function LookRows(props: { owners: Address[]; look: OwnersLook }) {
  const at = (o: Address) => props.look.signers[o.toLowerCase()]!
  const yours = (s: OwnersLook['signers'][string]) => s.yours && <span class="sr-only">, {HASH_WORDS}</span>
  if (props.look.look === 'b')
    return (
      <ul class="safe-check__signers" data-testid="owners-look" data-look="b">
        {props.owners.map((o) => {
          const s = at(o)
          const state = kindState(s)
          return (
            <li key={o} class="safe-check__signer" data-state={state}>
              <AddrPic address={o} hash={s.yours} />
              <span class="safe-check__who">
                {s.name && <span>{s.name}</span>}
                <ShortAddr value={o} />
              </span>
              <span class={`state-mark state-mark--${state}`}>
                <Glyph id={KIND_GLYPH[state]} />
                {KIND_WORDS[s.kind]}
                {yours(s)}
              </span>
            </li>
          )
        })}
      </ul>
    )
  return (
    <ul class="list" data-testid="owners-look" data-look="a">
      {props.owners.map((o) => {
        const s = at(o)
        return (
          <li key={o} class="list-row">
            <AddrPic address={o} hash={s.yours} />
            <span class="list-row__main">
              {s.name && <span class="list-row__title">{s.name}</span>}
              {s.name ? <span class="list-row__meta"><ShortAddr value={o} /></span> : <ShortAddr value={o} />}
              <span class="list-row__meta">
                {KIND_WORDS[s.kind]}
                {yours(s)}
              </span>
            </span>
          </li>
        )
      })}
    </ul>
  )
}

export function OwnersScreen(props: { chain: number; safe: Address; look?: OwnersLook }) {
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
      {view && props.look ? <LookRows owners={view.state.owners} look={props.look} /> : view?.state.owners.map(owner => <div key={owner} class="addr-pic-row"><AddrPic address={owner} /><code>{owner}</code></div>)}
    </Screen>
  )
}

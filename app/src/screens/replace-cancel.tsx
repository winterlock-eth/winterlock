// Replace and cancel at a Safe nonce (lib/replace.ts): this browser's one-time keys left at a
// pending transaction's nonce, the Replace button on its screen, the notice before a replacement
// or cancel is signed, and the choice of nonce for a new transfer.

import { useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { useApp } from '../app'
import { type TreeRecord, txDeviceOf, usesOf } from '../lib/db'
import { short } from '../lib/chain'
import { type Quoted, adminProposeTx, adminQuote } from '../lib/admin-flows'
import { reserved } from '../lib/reserve'
import { sendReplace } from '../lib/send-routes'
import { KEYS_PER_NONCE, type NonceChoices, type NonceOption, checkUnlisted, keysLeft, nonceChoices, refusal } from '../lib/replace'
import { ErrorLine, HoldButton, Panel, Progress, Term, go, useAction } from '../ui'

/** The sentences this file adds or changes (#70, #124), in one place for the wording read. */
const TEXTS = {
  /** the tag before the last key's notice (KeysNotice): the tag is shown in capitals */
  lastKey: 'last key at this nonce',
  /** an open nonce in the new transfer's choice, short enough for the 360 px panel */
  inPlaceOf: (nonce: number, pending: number) => `${nonce}, in place of ${pending === 1 ? 'the one' : `the ${pending}`} pending`,
  /** the keys left at a pending transaction's nonce, out of its two (KeysLine, #124): the term,
   * then "for nonce 3: 2 of 2 left"; "up to" where the offline phone holds them, as this browser
   * sees only the uses it was told of */
  yourKeys: 'Your one-time keys',
  keysLeft: (nonce: number, left: number, upTo: boolean) => `for nonce ${nonce}: ${upTo && left > 0 ? 'up to ' : ''}${Math.max(0, left)} of ${KEYS_PER_NONCE} left`,
}

type Loaded<T> = { state: 'loading' } | { state: 'error'; error: string } | ({ state: 'ready' } & T)

/** The nonces a new transaction of this browser can take on the Safe (nonceChoices), read while
 * `on`, and again when `refresh` changes. */
function useChoices(chain: number, safe: Address, on: boolean, refresh: number): Loaded<{ choices: NonceChoices }> {
  const app = useApp()
  const [got, setGot] = useState<Loaded<{ choices: NonceChoices }>>({ state: 'loading' })
  useEffect(() => {
    if (!on || !app.adminDevice) return
    let live = true
    nonceChoices(app.env, app.adminDevice, chain, safe).then(
      (choices) => live && setGot({ state: 'ready', choices }),
      (e) => live && setGot({ state: 'error', error: short(e) }),
    )
    return () => {
      live = false
    }
  }, [on, refresh])
  return got
}

export type NonceKeys = Loaded<{ choices: NonceChoices; option: NonceOption | null }>

/** This browser's keys at `nonce` on the Safe, read again when `refresh` changes; nothing is read
 * while `nonce` is null. `option` is null for a nonce that is neither open nor the next free one. */
export function useNonceKeys(chain: number, safe: Address, nonce: number | null, refresh = 0): NonceKeys {
  const got = useChoices(chain, safe, nonce !== null, refresh)
  if (got.state !== 'ready') return got
  return { ...got, option: got.choices.options.find((o) => o.nonce === nonce) ?? null }
}

/** The keys left at the nonce, once they are known; null otherwise. */
export const leftAt = (k: NonceKeys): number | null => (k.state === 'ready' && k.option ? k.option.left : null)

/** Whether a cancel can go at the nonce: transactions that count are pending there (queue-trust.ts),
 * and this browser has a key left there. */
export const canCancel = (k: NonceKeys): boolean => k.state === 'ready' && !!k.option && !k.option.next && !!k.option.left

const keysWord = (n: number) => (n <= 0 ? 'no one-time keys' : `${n} one-time key${n === 1 ? '' : 's'}`)

/** Who holds the one-time keys, as a line's subject: the offline phone where the transaction keys
 * are on it (lib/companion.ts), else this browser (#109). */
export function useKeyHolder(): { holder: string; its: string } {
  const dev = useApp().adminDevice
  return dev && txDeviceOf(dev) === 'phone' ? { holder: 'Your phone', its: 'Your phone’s' } : { holder: 'This browser', its: 'This browser’s' }
}

/** No new signature is available here, even if the queue has lost both transactions. */
function SpentNonce({ nonce }: { nonce: number }) {
  return (
    <p class="t-small" data-testid="nonce-recovery">
      Both keys for nonce {nonce} are spent. Later transactions must wait. Review a transaction already signed at this nonce and execute it only if you still want it.
      Otherwise, use another paired device or pair a fresh key in a free slot with your admin key and join this Safe. Keep your current profile.
    </p>
  )
}

/** The home still shows how to recover if neither signed transaction is in the queue. */
export function CurrentNonce(props: { tree: TreeRecord; nonce: number; refresh: number }) {
  const { env } = useApp()
  const { tree, nonce } = props
  const [left, setLeft] = useState<number | null>(null)
  useEffect(() => {
    let live = true
    usesOf(env.db, tree.chain, tree.safe, tree.root).then(
      (uses) => live && setLeft(keysLeft(tree, uses, nonce)),
      () => live && setLeft(null),
    )
    return () => { live = false }
  }, [env.db, tree.id, nonce, props.refresh])
  if (left === 1) return <ReserveNotice key={tree.id + '/' + nonce} chain={tree.chain} safe={tree.safe} nonce={nonce} />
  return left === 0 ? <SpentNonce nonce={nonce} /> : null
}

// With no queue entry there is no transaction screen to reach Reject from. A plain part of the
// home, ruled above.
function ReserveNotice({ chain, safe, nonce }: { chain: number; safe: Address; nonce: number }) {
  const { env, adminDevice } = useApp()
  const act = useAction()
  const [quote, setQuote] = useState<Quoted | null>(null)
  if (!adminDevice) return null
  const check = () => checkUnlisted(env, adminDevice, chain, safe, nonce)
  const review = async () => {
    const q = await act.run(async (step) => {
      step('Checking the queue for an existing transaction')
      await check()
      return adminQuote(env, chain, safe, { to: safe, value: 0n, data: '0x', operation: 0 }, nonce)
    })
    if (q) setQuote(q)
  }
  const sign = async () => {
    if (!quote) return
    const result = await act.run(async (step) => {
      step('Checking the queue again')
      await check()
      return adminProposeTx(env, adminDevice, chain, safe, quote.tx, step)
    })
    if (result) go(`/safe/${chain}/${safe}/tx/${result.hash}`)
  }
  return (
    <Panel testid="nonce-reserve">
      <p class="t-small">The last key for nonce {nonce} is reserved for cancellation. Check the <a href={`#/safe/${chain}/${safe}/waiting`}>queue</a> first.</p>
      <ErrorLine error={act.error} />
      {act.busy ? <Progress step={act.step} /> : quote ? (
        <>
          <p>Signing this cancel uses the last key here. It sends nothing and pays the relayer up to <span {...quote.mostAttrs}>{quote.most}</span>.
            The original can still execute until this cancel is executed. Collect the required signatures on this exact hash.</p>
          <code style={{ overflowWrap: 'anywhere' }}>{quote.quote.safeTxHash}</code>
          <HoldButton label="Hold to propose cancellation" onDone={sign} testid="unlisted-cancel" />
          <button type="button" class="btn btn--secondary" onClick={() => setQuote(null)}>Keep it</button>
        </>
      ) : <button type="button" class="btn btn--secondary" onClick={review}>Review a cancel for a missing transaction</button>}
    </Panel>
  )
}

/** On a pending transaction's screen, before the member chooses an action: how many of the two
 * one-time keys at its nonce are left (#124), in the screen's foot over its buttons. `wallet`: the
 * member's own Safe, "your wallet" in the line. */
export function KeysLine(props: { keys: NonceKeys; nonce: number; wallet?: boolean }) {
  const n = props.nonce
  const { holder, its } = useKeyHolder()
  if (props.keys.state === 'error')
    return (
      <p class="t-small t-muted" data-testid="nonce-keys-error">
        {its} keys for nonce {n} can’t be read now, so it offers no replacement or cancel: {props.keys.error}
      </p>
    )
  if (props.keys.state !== 'ready' || !props.keys.option) return null
  const left = props.keys.option.left
  const offline = props.keys.choices.offline
  if (left === null)
    return (
      <p class="t-small t-muted" data-testid="nonce-keys" data-left="">
        Nonce {n} is outside {its.toLowerCase()} key tree for {props.wallet ? 'your wallet' : 'the Safe'}: it can’t sign there.
      </p>
    )
  return (
    <>
      <p class="t-small" data-testid="nonce-keys" data-left={left}>
        <Term
          tip={offline ? `This browser has seen ${2 - left} of two keys used at nonce ${n}. ${holder} checks its own records before signing.` : `${holder} has ${keysWord(left)} left for nonce ${n}${left >= 2 ? '. Each new transaction it signs at this nonce (a confirmation, a replacement or a cancel) uses one.' : left === 1 ? ': it can sign one more transaction there, and no other after that.' : ': it can sign no other transaction there.'}`}
        >
          {TEXTS.yourKeys}
        </Term>{' '}
        {TEXTS.keysLeft(n, left, !!offline)}
      </p>
      {left === 0 && <SpentNonce nonce={n} />}
    </>
  )
}

/** Before a replacement or cancel is signed: the keys left at its nonce, and whether this is the
 * last key there; the phone named where it holds them (#109). */
export function KeysNotice(props: { nonce: number; left: number }) {
  const n = props.nonce
  const { holder } = useKeyHolder()
  const offline = txDeviceOf(useApp().adminDevice!) !== 'browser'
  return (
    <p class={props.left >= 2 ? 't-small' : undefined} data-testid="keys-notice" data-left={props.left}>
      {props.left === 1 && (
        <>
          <span class="state-mark state-mark--chip state-mark--pending">{TEXTS.lastKey}</span>{' '}
        </>
      )}
      {holder} has {offline && props.left > 0 ? 'at most ' : ''}{keysWord(props.left)} left for nonce {n}
      {props.left >= 2 && (offline ? `. Check the remaining keys on ${holder.toLowerCase()} before signing.` : '. Signing this uses one and leaves one.')}
      {props.left === 1 && `, and signing this uses it. After this, ${holder.toLowerCase()} can sign no other transaction at nonce ${n}.`}
      {props.left <= 0 && ': it can’t sign this.'}
    </p>
  )
}

/** On a pending transaction's screen: Replace, which opens a new transfer at its nonce, filled in
 * from the transaction `hash` (#70), while this browser has a key left there and the relayer's
 * queue has room for another proposal. On `chain`, the transaction's network; `home`: the network
 * the account's Home acts on, where it is another, where its way back leads (lib/send-routes.ts,
 * sendReplace; #195). */
export function ReplaceAction(props: { chain: number; safe: Address; nonce: number; keys: NonceKeys; hash?: string; home?: number }) {
  const k = props.keys
  if (k.state !== 'ready' || !k.option || !k.option.left) return null
  if (k.option.left === 1 && !k.option.backup) return <p class="t-small" data-testid="replace-reserved">{reserved}</p>
  if (k.option.room)
    return (
      <p class="t-muted t-small" data-testid="replace-room">
        No replacement from here. {k.option.room}
      </p>
    )
  return (
    <button type="button" class="btn btn--secondary" data-testid="replace" onClick={() => go(sendReplace(props.chain, props.safe, props.nonce, props.hash, props.home))}>
      Replace…
    </button>
  )
}

/** A new transfer's nonce: the next free one, or an open one, to replace what is pending there.
 * Shown where something is pending, or where a nonce was asked for. `value` null: the next free one. */
export function NonceChoice(props: { chain: number; safe: Address; value: number | null; onChange: (n: number | null) => void }) {
  const got = useChoices(props.chain, props.safe, true, 0)
  if (got.state === 'error' && props.value !== null)
    return (
      <p class="error" data-testid="nonce-choice-error">
        {got.error}
      </p>
    )
  if (got.state !== 'ready') return null
  const c = got.choices
  const spent = c.options.some((o) => o.nonce === c.safeNonce && o.left === 0)
  if (c.options.length < 2 && props.value === null) return spent ? <SpentNonce nonce={c.safeNonce} /> : null
  const chosen = props.value ?? c.next
  const why = props.value !== null ? refusal(c, props.value, 'replace') : null
  const label = (o: NonceOption) => {
    if (o.next) return `${o.nonce}, the next free one`
    if (o.left === null) return `${o.nonce}: outside the key tree`
    if (o.left === 0) return `${o.nonce}: no keys left here`
    if (o.room) return `${o.nonce}: no room for yours in the relayer’s queue`
    return TEXTS.inPlaceOf(o.nonce, o.pending)
  }
  return (
    <>
      <label>
        Nonce
        <select class="input"
          data-testid="nonce-choice"
          value={String(chosen)}
          onChange={(e) => {
            const n = Number((e.target as HTMLSelectElement).value)
            props.onChange(n === c.next ? null : n)
          }}
        >
          {c.options.map((o) => (
            <option key={o.nonce} value={String(o.nonce)} disabled={!o.next && !!refusal(c, o.nonce, 'replace')}>
              {label(o)}
            </option>
          ))}
          {!c.options.some((o) => o.nonce === chosen) && (
            <option value={String(chosen)} disabled>
              {chosen}
            </option>
          )}
        </select>
      </label>
      {spent && <SpentNonce nonce={c.safeNonce} />}
      {why ? (
        <p class="error" data-testid="nonce-choice-error">
          {why}
        </p>
      ) : (
        props.value !== null &&
        props.value !== c.next && (
          <p class="t-small t-muted" data-testid="nonce-replaces">
            Whichever transaction at nonce {props.value} is executed first uses it up, and the others there can’t execute any more.
          </p>
        )
      )}
    </>
  )
}

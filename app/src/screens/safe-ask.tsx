// Read-only Safe inspection for the design catalog. No enrollment or signing.
import { useState } from 'preact/hooks'
import { type Address, getAddress, isAddress, isAddressEqual } from 'viem'
import { AddrBlocks, Glyph, Screen, ShortAddr, Term } from '../ui'
import { type CheckState, SafeCheck, checkWords } from './safe-check'
import type { Missing } from './name-field'
import { parseAddress } from '../lib/flows'
import type { SafeSigners } from '../lib/safe-check'

const TEXTS = {
  addsLine: 'One of the Safe’s signers adds this address',
  addsTip: (safeApp: boolean) =>
    `In their wallet, one of the Safe’s signers adds this address as a signer${safeApp ? ' (in Safe{Wallet}: Settings, then Setup, then Add new signer)' : ''}, and as many signers as the Safe needs sign that.`,
  /** the same where the Safe check shows a way forward (#136), as it words it: its signers replace
   * with this address the key the check names, else "a key" ("a signer" where one it may replace
   * isn't a key), or as many as the check gives, this address one of the Winterlock signers; where
   * the check also offers raising the threshold, adding this address with the threshold raised to
   * the check's number, of one signer more. `them`: "that key" in the tip, or "those 2 keys with
   * Winterlock signers, one"; `raise`: the line's part on raising, or nothing */
  replacesLine: {
    before: 'One of the Safe’s signers replaces',
    what: (count: number, keys: boolean) => (count === 1 ? (keys ? 'a key' : 'a signer') : `${count} ${keys ? 'keys' : 'signers'} with Winterlock signers, one`),
    after: 'with this address',
    raise: (to: number, n: number) => `, or adds it and raises the threshold to ${to} of ${n}`,
  },
  replacesTip: (safeApp: boolean, them: string, raise: string, keys: boolean) =>
    `In their wallet, one of the Safe’s signers replaces ${them} with this address${raise}${safeApp ? ' (in Safe{Wallet}: Settings, then Setup)' : ''}, and as many signers as the Safe needs sign that. Added beside the ${keys ? 'keys' : 'signers'} it has, with the threshold as it is, your Winterlock signer protects nothing: they could still sign without it.`,
  /** in place of the ask while the Safe check reads, and once it has failed (#153); `askRetry` where
   * the check shows "Check again" */
  askReading: 'Checking the Safe’s signers…',
  askFailed: 'What to ask the Safe’s signers couldn’t be worked out: its signers couldn’t be checked.',
  askRetry: 'Check again above.',
  compare: 'Compare the first and last 8 characters',
  compareWith: 'with the ones you wrote down.',
}

/** What the not-listed panel asks the Safe's signers to do with this address (#136). */
export type JoinAsk = { kind: 'add' } | { kind: 'replace'; key: Address | null; count: number; keys: boolean; raise: { to: number; of: number } | null }

/** The ask from the Safe check's result: where the check shows a way forward, replacing as it says,
 * and where it offers raising the threshold, that too, counting this address among the signers;
 * else (the Safe protected, or the check with no way forward) adding. */
export function joinAsk(r: SafeSigners): JoinAsk {
  const way = checkWords(r).way
  if (!way || !r.wayForward) return { kind: 'add' }
  return { kind: 'replace', key: way.replace.key, count: r.wayForward.replace.count, keys: way.replace.keys, raise: way.raise ? { to: way.raise.to, of: r.signers.length + 1 } : null }
}

/** The ask in words: the line, around the key it names (`key`, shown short), and its tip. */
export function askWords(a: JoinAsk, safeApp: boolean): { before: string; key: Address | null; after: string; tip: string } {
  if (a.kind === 'add') return { before: TEXTS.addsLine, key: null, after: '', tip: TEXTS.addsTip(safeApp) }
  const R = TEXTS.replacesLine
  const raise = a.raise ? R.raise(a.raise.to, a.raise.of) : ''
  const them = a.count === 1 ? `that ${a.keys ? 'key' : 'signer'}` : `those ${R.what(a.count, a.keys)}`
  return { before: a.key ? R.before : `${R.before} ${R.what(a.count, a.keys)}`, key: a.key, after: `${R.after}${raise}`, tip: TEXTS.replacesTip(safeApp, them, raise, a.keys) }
}

/** The not-listed panel's ask, or where the Safe check is while it has none to give (#153). */
export type AskState = JoinAsk | { kind: 'reading' } | { kind: 'failed'; retry: boolean }

/** No ask while the check reads or once it has failed, so no one passes on one it would change;
 * else the ask from its result. */
export function askState(s: CheckState): AskState {
  return s.kind === 'read' ? joinAsk(s.result) : s
}

/** The not-listed panel's ask (join-ask-signers), with the line to compare this address; while the
 * check reads, "Checking the Safe’s signers…" as a pending state mark; once it has failed, that the
 * ask couldn't be worked out, and where to check again if the check can. */
export function SignersAsk(props: { ask: AskState; safeApp: boolean }) {
  const { ask } = props
  const compare = (
    <>
      <strong>{TEXTS.compare}</strong> {TEXTS.compareWith}
    </>
  )
  if (ask.kind === 'reading' || ask.kind === 'failed')
    return (
      <>
        <p data-testid="join-ask-signers" data-ask={ask.kind}>
          {ask.kind === 'reading' ? (
            <span class="state-mark state-mark--pending">
              <Glyph id="state-part" />
              {TEXTS.askReading}
            </span>
          ) : (
            `${TEXTS.askFailed}${ask.retry ? ` ${TEXTS.askRetry}` : ''}`
          )}
        </p>
        <p>{compare}</p>
      </>
    )
  const asked = askWords(ask, props.safeApp)
  return (
    <p data-testid="join-ask-signers" data-ask={ask.kind}>
      <Term tip={asked.tip}>
        {asked.before}
        {asked.key && (
          <>
            {' '}
            <ShortAddr value={asked.key} />
          </>
        )}
        {asked.after && ` ${asked.after}`}
      </Term>
      . {compare}
    </p>
  )
}

/** What the address's field says in its label's place once Check finds no address in it (#315): what
 * to do, one line at 320 px each. */
export const ADDRESS_TEXTS = {
  wrong: 'Not an address: 0x and 40 hex digits',
  typo: 'Checksum doesn’t match: look for a typo',
}

/** The address in `draft` (lib/flows.ts, parseAddress), or what its field says in its label's place:
 * `empty` for nothing typed, else what is wrong with it. */
export function readAddress(draft: string, empty: string): { address: Address } | { wrong: string } {
  if (!draft.trim()) return { wrong: empty }
  try {
    return { address: parseAddress(draft) }
  } catch {
    // forty digits, their capitals off: a typo; anything else is no address
    return { wrong: isAddress(draft.trim().replace(/^[a-z0-9]+:/i, ''), { strict: false }) ? ADDRESS_TEXTS.typo : ADDRESS_TEXTS.wrong }
  }
}

/** The Safe's address and Check: the screen's main action until a Safe is named, then secondary
 * (#116: never the browser's own button). With an `id`, the form's, Check stands elsewhere: in the
 * screen's foot (SafeCheckButton). `need`: the field marked missing where Check found no address in
 * it (name-field.tsx, useMissing; #315), `wrong` in its label's place, said for a screen reader too,
 * as focus may be in the field already; typing takes it away. */
export function SafeField(props: { label: string; draft: string; onDraft: (v: string) => void; named: boolean; onCheck: (e: Event) => void; id?: string; need?: Missing; wrong?: string }) {
  const { need } = props
  const missing = !!need?.missing
  return (
    <form class="actions" id={props.id} onSubmit={props.onCheck}>
      <label ref={need?.field} class={missing ? 'field field--missing' : 'field'} onAnimationEnd={(e) => e.currentTarget.classList.remove('is-shaking')}>
        <span class="field__label" data-testid="join-safe-label">
          {missing ? props.wrong : props.label}
        </span>
        <input
          ref={need?.input}
          class="input"
          id="join-safe"
          data-testid="join-safe-input"
          autocomplete="off"
          placeholder="0x…"
          aria-invalid={missing || undefined}
          value={props.draft}
          onInput={(e) => {
            need?.clear()
            props.onDraft((e.target as HTMLInputElement).value)
          }}
        />
      </label>
      <span class="sr-only" aria-live="polite">
        {missing ? props.wrong : ''}
      </span>
      {!props.id && <SafeCheckButton named={props.named} />}
    </form>
  )
}

/** Check: of the form it stands in, or of the one `form` names (SafeField). */
export function SafeCheckButton(props: { named: boolean; form?: string }) {
  return (
    <button type="submit" form={props.form} class={props.named ? 'btn btn--secondary' : 'btn btn--primary'} data-testid="join-check">
      Check
    </button>
  )
}

/** Show only the sample address and the result for this Safe. A listed signer
 * needs no instructions for joining. */
export function SignerPreview({ check, owner }: { check: CheckState; owner: Address }) {
  if (check.kind === 'read' && check.result.signers.some(s => isAddressEqual(s.address, owner))) return null
  return (
    <>
      <p class="t-small">Sample signer for this preview only. Never add it to a real Safe.</p>
      <AddrBlocks value={owner} testid="sample-signer" />
      <SignersAsk ask={askState(check)} safeApp={false} />
    </>
  )
}

export function InspectSafe({ safe, chain, owner }: { safe?: string; chain: string; owner: Address }) {
  const [draft, setDraft] = useState(safe ?? '')
  const [address, setAddress] = useState(safe && isAddress(safe) ? getAddress(safe) : undefined)
  const [check, setCheck] = useState<CheckState>({ kind: 'reading' })
  // The result and prompt apply only to the address that was checked.
  function edit(value: string) {
    setDraft(value)
    setAddress(undefined)
    setCheck({ kind: 'reading' })
  }

  return (
    <Screen title="Check a Safe" back="/">
      <SafeField
        label="Safe address"
        draft={draft}
        onDraft={edit}
        named={!!address}
        onCheck={(e) => {
          e.preventDefault()
          if (isAddress(draft)) setAddress(getAddress(draft))
        }}
      />
      {address && (
        <>
          <SafeCheck key={address} chain={Number(chain)} safe={address} you={owner} onState={setCheck} />
          <SignerPreview check={check} owner={owner} />
        </>
      )}
    </Screen>
  )
}

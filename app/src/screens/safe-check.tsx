// Read-only verdict for a Safe in the inspection preview and signers list.
// The words come from checkWords and failureWords, apart from the markup, so the tests read them.
//
// The rules the words keep: an address with no signature found is "No signature seen", never
// "never signed" (a signature given off chain leaves no trace), and with Safe's service read only
// in part, it wasn't found in the part read; a key whose signatures Safe's service couldn't give is
// "not checked"; a Safe with a module is never called protected; the way forward is replacing a key
// or raising the threshold, never adding a signer, and the key it would replace is marked in its
// row, not named in the button; a claim goes no further than "designed to resist quantum
// computers".

import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { short } from '../lib/chain'
import { CHAINS } from '../lib/chains'
import { type BookEntry, type Known, type LookAlike, TEXTS as BOOK_CHECK_TEXTS, bookName, howAlike } from '../lib/recipients'
import { TEXTS as RPC_TEXTS } from '../lib/rpc-errors'
import { shortAddress } from '../lib/wallet-view'
import { type AddressCheck, type SafeSigners, SafeCheckError, type ServiceHistory, type Signer, type Verdict, type WayForward, checkSafeSigners, signsHashBased } from '../lib/safe-check'
import { AddrPic, ErrorLine, Glyph, HoldButton, ShortAddr, Term, icon } from '../ui'
import { SignKey } from './ask-team'
import type { SignerKinds } from './owners'
import { BOOK_TEXTS, BookNaming, Compare } from './recipients'

const plural = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`
const chainName = (id: number) => CHAINS.find((c) => c.id === id)?.name ?? `chain ${id}`

/** Never "never signed": the end of the tip of an address with no signature seen. */
const OFF_CHAIN = '“Not seen” isn’t “never signed”: it may have signed on another network, for another Safe, or off chain, as a sign-in or a permit, which leaves no trace.'
/** What an address with no code may be: a Winterlock signer not created on this chain yet, as
 * Signers and threshold says too (lib/owners.ts; screens/owners.tsx, a signer's row). */
export const NO_CODE = 'an ordinary key, or a Winterlock signer not created here yet'
/** The start of the tip of a key with no transaction. */
const noCode = (chain: string) => `No code on ${chain}: ${NO_CODE}.`
/** What the protected verdict covers, and no more. */
const SCOPE = 'The check covers who can sign for this Safe, nothing more.'
/** The chip on each signer the way forward would replace. */
const TO_REPLACE = 'To replace'

/** The sentences of the check, in one place for the wording read. */
export const TEXTS = {
  /** over the verdict: the section's name */
  label: 'Quantum check',
  reading: 'Checking its signers',
  needs: (n: number) => (n === 1 ? 'signer must sign' : 'signers must sign'),
  you: 'You',
  /** a signer's short line, and its tip */
  undeployed: (chain: string) => ({ text: 'Signer not deployed', tip: `There is no code at this address on ${chain}. The check can’t verify how it will sign.` }),
  hashBased: { text: 'Hash-based signer', tip: 'A standard owner that signs with a hash-based key, designed to resist quantum computers.' },
  /** a signer of another make whose verifier the check doesn't know, or with a frame module */
  hashBasedUnknown: { text: 'Standard owner · can’t tell', tip: 'Its verifier isn’t one the check knows, or a frame module can also sign for it, so the check can’t tell how it signs.' },
  signed: 'Key · has signed',
  sent: (n: number, chain: string) => `It has sent ${plural(n, 'transaction')} on ${chain}, so its public key is known.`,
  atService: (n: number) => `Safe’s Transaction Service holds ${plural(n, 'signature')} by it for this Safe, which anyone can read, so its public key is known.`,
  delegated: 'It signed an EIP-7702 delegation, so its public key is known.',
  published: { text: 'Key · private key is public', tip: 'Its private key is published, as a development tool’s default account is: anyone can sign with it.' },
  /** an address with no code and no signature found: a key, or a signer not created on this chain yet */
  notKnown: 'No signature seen',
  notKnownTip: (chain: string, complete: boolean) =>
    `${noCode(chain)} ${complete ? `No transaction by it on ${chain}, and no signature at Safe’s Transaction Service for this Safe.` : `No transaction by it on ${chain}, and no signature in the part of this Safe’s history at Safe’s Transaction Service that was read: the service holds more.`} ${OFF_CHAIN}`,
  notChecked: 'Signatures not checked',
  notCheckedTip: (chain: string, why: Extract<ServiceHistory, { state: 'not-read' }>['why']) =>
    `${noCode(chain)} It has sent no transaction on ${chain}. ${
      {
        off: 'Safe’s Transaction Service is switched off in Settings, so its signatures there weren’t checked.',
        'not-indexed': 'Safe’s Transaction Service has no record of this Safe yet, so its signatures there weren’t checked.',
        'rate-limited': 'Safe’s Transaction Service turned down more requests for now, so its signatures there weren’t checked. Check again in a minute.',
        failed: 'Safe’s Transaction Service didn’t answer, so its signatures there weren’t checked.',
      }[why]
    }`,
  passkey: { text: 'Passkey', tip: 'A passkey signs with an elliptic curve, and its public key is stored on the chain.' },
  /** Safe's shared passkey signer with no key set up for this Safe */
  passkeyNone: { text: 'Passkey · no key set up', tip: 'A shared passkey signer with no key set up for this Safe: it can’t sign until one is.' },
  safe: {
    protected: { text: 'Another Safe · protected', tip: 'Its own signers can’t sign without one designed to resist quantum computers.' },
    /** its own keys known to have signed can reach its threshold */
    signed: { text: 'Another Safe · keys have signed', tip: 'Its own ordinary keys can sign for it without a hash-based signer, and enough of them are known to have signed.' },
    /** its own signers that aren't quantum-safe can reach its threshold, but not those known to have signed alone */
    notYet: { text: 'Another Safe · not protected yet', tip: 'Its own ordinary keys can sign for it without a hash-based signer.' },
    unknown: { text: 'Another Safe · can’t tell', tip: 'The check can’t tell how its own signers sign.' },
  },
  contract: { text: 'Contract · can’t tell', tip: 'A contract the check doesn’t recognise: how it signs depends on its code.' },
  /** a contract the wallet recognises as a Winterlock signer by its code: a label, never a check */
  winterlock: { text: 'Winterlock signer', tip: 'The wallet recognises a Winterlock signer by its code. That’s a label: the check can’t tell how it signs.' },
  /** the member's own, as the wallet's read labels it: the same label, said as theirs */
  yourWinterlock: { text: 'Your Winterlock signer', tip: 'The wallet recognises a Winterlock signer by its code. That’s a label: the check can’t tell how it signs.' },
  unread: { text: 'Signer · not checked', tip: 'Your RPC endpoint didn’t answer for this signer.' },
  /** an address checked on its own, not as a Safe's signer (accountWords): where the tips above name
   * "this Safe" */
  account: {
    notKnownTip: (chain: string) =>
      `There’s no code at this address on ${chain}: an ordinary key, or a Safe or Winterlock signer not created here yet. No transaction by it on ${chain}. “Not seen” isn’t “never signed”: it may have signed on another network, for a Safe, or off chain, as a sign-in or a permit, which leaves no trace.`,
    passkeyShared: { text: 'Passkey', tip: 'Safe’s shared passkey signer: each Safe that uses it has a key of its own in it, so on its own it can’t be judged.' },
  },
  /** the verdict's title, and its tip */
  protected: 'A hash-based signer must sign',
  protectedTip: (t: number, n: number, which: string) =>
    `${n === 1 ? `Its one signer is ${which}, designed to resist quantum computers.` : t === n ? `All ${n} of its signers must sign, and at least one is ${which}, designed to resist quantum computers.` : `Whichever ${t} of its ${n} signers sign, at least one is ${which}, designed to resist quantum computers.`} ${SCOPE}`,
  notProtected: 'Not protected yet',
  notProtectedTip: (lead: string, one: boolean) =>
    `${lead} ${one ? 'Its signatures rest on an elliptic curve' : 'Their signatures rest on elliptic curves'}: whoever could work out a private key from its public key could sign with it, and a key’s public key is known once it has signed.`,
  noneSafe: (n: number) => (n === 1 ? 'Its one signer isn’t designed to resist quantum computers.' : `None of its ${n} signers is designed to resist quantum computers.`),
  canSignWithout: (v: number, which: string) => `${v} of its signers can sign without ${which}.`,
  cannotTell: {
    'unofficial-safe': {
      title: 'Not made of Safe’s official contracts',
      tip: 'It answers like a Safe, but isn’t made of Safe’s official contracts, so its signers may not mean what they mean in a Safe. The check stops there.',
    },
    'no-threshold': { title: 'This Safe was never set up', tip: 'Its threshold is 0.' },
    'unknown-owners': { title: 'Can’t tell' },
  },
  unknownOwnersTip: (u: number) => `The check can’t tell how ${u === 1 ? 'one of its signers signs' : `${u} of its signers sign`}, and that could make the difference.`,
  modules: (m: number) => (m === 1 ? 'A module can act without the signers' : `${m} modules can act without the signers`),
  modulesTip: 'The check doesn’t judge what a module can do, so it can’t call this Safe protected.',
  /** under the way forward, where a module is enabled and the verdict doesn't say so */
  modulesToo: (m: number) => (m === 1 ? 'A module can also act without the signers.' : `${m} modules can also act without the signers.`),
  /** the way forward: the one key the check names, marked `toReplace` in its row */
  replaceIt: 'Replace with a hash-based signer',
  replaceAKey: 'Replace a key with a hash-based signer',
  replaceKeys: (n: number) => `Replace ${n} keys with hash-based signers`,
  /** where a signer it may replace isn't a key: one the check can't tell, another Safe */
  replaceASigner: 'Replace a signer with a hash-based signer',
  replaceSigners: (n: number) => `Replace ${n} signers with hash-based signers`,
  /** beside each signer the way forward would replace */
  toReplace: TO_REPLACE,
  /** the verdict's tip, after its reason, while there is a way forward: replacing `count` of the
   * `of` signers marked "To replace" (keys, where each is one) makes a verified hash-based signer sign;
   * adding one beside them doesn't */
  wayTip: (count: number, of: number, keys: boolean) => {
    const what = keys ? 'key' : 'signer'
    const them = count === 1 ? (of === 1 ? `the ${what}` : `one of the ${what}s`) : count === of ? `the ${count} ${what}s` : `${count} of the ${what}s`
    return `Replacing ${them} marked “${TO_REPLACE}” with ${count === 1 ? 'a verified hash-based signer' : 'verified hash-based signers'} means one must sign; adding one alone doesn’t.`
  },
  /** "it": the Winterlock signer the rows and the replace button name ("Or require the Winterlock
   * signer: 3 of 3" wrapped at 320 px); `raiseNamed` where the quantum-safe signers are all of
   * another make, which "it" wouldn't name */
  raise: (to: number, n: number) => `Or require it: ${to} of ${n}`,
  raiseNamed: (which: string, to: number, n: number) => `Or require ${which}: ${to} of ${n}`,
  raiseTo: (to: number, n: number) => `Or raise the threshold to ${to} of ${n}`,
  checkAgain: 'Check again',
  /** why there is no answer: one sentence each */
  failure: {
    'unsupported-network': (chain: string) => `Signers can’t be checked on ${chain} yet.`,
    'no-contract': (chain: string) => `There’s no Safe at this address on ${chain} yet.`,
    'not-a-safe': (chain: string) => `This address isn’t a Safe on ${chain}.`,
    'wrong-chain': (chain: string) => `Your RPC endpoint for ${chain} is on another network.`,
    rpc: (reason: keyof typeof RPC_TEXTS.reason) => `Your RPC endpoint ${RPC_TEXTS.reason[reason]}.`,
    other: 'The signers couldn’t be checked.',
  },
}

export type MarkState = 'protected' | 'danger' | 'pending' | 'unknown'

export interface Words {
  text: string
  tip?: string
}

export interface SignerWords {
  address: Address
  /** the member's own Winterlock signer */
  you: boolean
  state: MarkState
  line: Words
  /** marked "To replace": the signer the way forward would replace, or each it may replace */
  toReplace: boolean
}

export interface CheckWords {
  /** beside the threshold's numerals */
  needs: string
  signers: SignerWords[]
  verdict: { kind: Verdict['kind']; title: string; tip: string }
  /** null while the signers that aren't quantum-safe can't reach the threshold */
  way: {
    /** `key`: the one signer the check would replace, marked in its row; `keys`: every signer it
     * may replace is a key, so the words say "key"; `first` and `among`: where a change of signers
     * starts, and the signers it may replace; `marked`: the rows marked "To replace", the choice
     * where the check makes one, else every candidate */
    replace: { text: string; key: Address | null; keys: boolean; first: Address; among: Address[]; marked: Address[] }
    raise: { text: string; to: number } | null
  } | null
  /** a module the verdict doesn't name: said under the way forward */
  warning: string | null
}

function signerWords(s: Signer, r: Pick<SafeSigners, 'serviceHistory'>, chain: string, you?: Address, kinds?: SignerKinds): Omit<SignerWords, 'toReplace'> {
  const own = !!you && isAddressEqual(s.address, you)
  const out = (state: MarkState, line: Words) => ({ address: s.address, you: own, state, line })
  // protected only where the library classes it hash-based
  switch (s.kind) {
    case 'undeployed':
      return out('unknown', TEXTS.undeployed(chain))
    case 'hash-based':
      return s.quantumSafe === true ? out('protected', TEXTS.hashBased) : out('unknown', TEXTS.hashBasedUnknown)
    case 'passkey':
      // the library can't tell only for the shared passkey signer with no key set up
      return s.quantumSafe === false ? out('danger', TEXTS.passkey) : out('unknown', TEXTS.passkeyNone)
    case 'safe':
      switch (s.class) {
        case 'hash-based':
          return out('protected', TEXTS.safe.protected)
        case 'exposed':
          return out('danger', TEXTS.safe.signed)
        case 'not-known':
          return out('pending', TEXTS.safe.notYet)
        case 'unknown':
          return out('unknown', TEXTS.safe.unknown)
      }
    case 'contract':
      return out('unknown', kinds?.[s.address.toLowerCase()]?.kind === 'winterlock' ? (own ? TEXTS.yourWinterlock : TEXTS.winterlock) : TEXTS.contract)
    case 'unknown':
      return out('unknown', TEXTS.unread)
    case 'key': {
      if (s.published) return out('danger', TEXTS.published)
      if (s.delegated) return out('danger', { text: TEXTS.signed, tip: TEXTS.delegated })
      const g = s.signed
      if (g.state === 'sent') return out('danger', { text: TEXTS.signed, tip: TEXTS.sent(g.transactions, chain) })
      if (g.state === 'at-service') return out('danger', { text: TEXTS.signed, tip: TEXTS.atService(g.signatures) })
      const h = r.serviceHistory
      if (g.state === 'not-read') return out('unknown', { text: TEXTS.notChecked, tip: TEXTS.notCheckedTip(chain, h.state === 'not-read' ? h.why : 'failed') })
      return out('pending', { text: TEXTS.notKnown, tip: TEXTS.notKnownTip(chain, h.state !== 'read' || h.complete) })
    }
  }
}

/** The way forward without the signers `labelled` (Max, Q246): among the others, none where they're
 * too few. Its choice stands where it names none of them; else the others are the choice only where
 * they're as many as it needs. */
function amongOthers(w: WayForward, labelled: (a: Address) => boolean): WayForward | null {
  const { count, candidates, choice } = w.replace
  const others = candidates.filter((a) => !labelled(a))
  if (others.length === candidates.length) return w
  if (others.length < count) return null
  return { ...w, replace: { count, candidates: others, choice: choice && !choice.some(labelled) ? choice : others.length === count ? others : null } }
}

/** The check's result in words: each signer's line, the verdict and the way forward. `you`: the
 * member's Winterlock signer, named "You". `kinds`: what the wallet's read labels each signer; a
 * Winterlock signer, another person's too, is never marked "To replace" (Max, Q246). */
export function checkWords(r: SafeSigners, opts: { you?: Address; kinds?: SignerKinds } = {}): CheckWords {
  const chain = chainName(r.chain)
  const n = r.signers.length
  const t = r.threshold
  const safe = r.signers.filter((s) => s.quantumSafe === true)
  const open = r.signers.filter((s) => s.quantumSafe === false)
  const the = safe.length === 1 ? 'the hash-based signer' : 'a hash-based signer'
  const v = r.verdict
  let verdict: CheckWords['verdict']
  if (v.kind === 'protected') verdict = { kind: v.kind, title: TEXTS.protected, tip: TEXTS.protectedTip(t, n, 'a hash-based signer') }
  else if (v.kind === 'not-protected') {
    // "none" only where every signer is known not to be quantum-safe
    const lead = open.length === n ? TEXTS.noneSafe(n) : TEXTS.canSignWithout(open.length, the)
    verdict = { kind: v.kind, title: TEXTS.notProtected, tip: TEXTS.notProtectedTip(lead, open.length === 1) }
  } else {
    const first = v.reasons[0]
    const title = first === 'modules' ? TEXTS.modules(r.modules) : TEXTS.cannotTell[first].title
    const tips = v.reasons.flatMap((x) =>
      x === 'modules' ? (x === first ? [TEXTS.modulesTip] : []) : x === 'unknown-owners' ? [TEXTS.unknownOwnersTip(r.signers.filter((s) => s.quantumSafe === null).length)] : [TEXTS.cannotTell[x].tip],
    )
    verdict = { kind: v.kind, title, tip: tips.join(' ') }
  }
  const modulesNamed = v.kind === 'cannot-tell' && v.reasons[0] === 'modules'
  const w = r.wayForward && amongOthers(r.wayForward, (a) => opts.kinds?.[a.toLowerCase()]?.kind === 'winterlock')
  let way: CheckWords['way'] = null
  if (w) {
    const { count, candidates, choice } = w.replace
    const key = choice?.length === 1 ? choice[0] : null
    // "key" only where every signer the words may mean is one: never for a signer the check can't
    // tell, or another Safe
    const keys = (choice ?? candidates).every((a) => r.signers.some((s) => isAddressEqual(s.address, a) && (s.kind === 'key' || s.kind === 'passkey') && s.quantumSafe === false))
    const text = key ? TEXTS.replaceIt : count === 1 ? (keys ? TEXTS.replaceAKey : TEXTS.replaceASigner) : (keys ? TEXTS.replaceKeys : TEXTS.replaceSigners)(count)
    const raise = w.raiseThreshold ? { to: w.raiseThreshold.to, text: safe.length === 0 ? TEXTS.raiseTo(w.raiseThreshold.to, n) : TEXTS.raiseNamed(the, w.raiseThreshold.to, n) } : null
    way = { replace: { text, key, keys, first: choice?.[0] ?? candidates[0], among: candidates, marked: choice ?? candidates }, raise }
    // the way forward's point, in the verdict's tip: on joining it shows no buttons (Max, 14 Dec)
    verdict = { ...verdict, tip: `${verdict.tip} ${TEXTS.wayTip(count, (choice ?? candidates).length, keys)}` }
  }
  const marked = way?.replace.marked ?? []
  return {
    needs: TEXTS.needs(n),
    signers: r.signers.map((s) => ({ ...signerWords(s, r, chain, opts.you, opts.kinds), toReplace: marked.some((a) => isAddressEqual(a, s.address)) })),
    verdict,
    way,
    warning: r.modules > 0 && !modulesNamed ? TEXTS.modulesToo(r.modules) : null,
  }
}

/** What the check says of an address that isn't a Safe, in a signer's own words (signerWords): the
 * same line and state, its tip the whole reason. `you`: the member's Winterlock signer. */
export function accountWords(a: Extract<AddressCheck, { kind: 'account' }>, you?: Address): { state: MarkState; line: Words } {
  const { signer } = a
  const chain = chainName(a.chain)
  if (signer.kind === 'key' && !signer.published && !signer.delegated && signer.signed.state === 'not-known') return { state: 'pending', line: { text: TEXTS.notKnown, tip: TEXTS.account.notKnownTip(chain) } }
  if (signer.kind === 'passkey' && signer.quantumSafe === null) return { state: 'unknown', line: TEXTS.account.passkeyShared }
  // the wallet knows its own signer: the label its own checks gave it
  if (signer.kind === 'contract' && you && isAddressEqual(signer.address, you)) return { state: 'unknown', line: TEXTS.yourWinterlock }
  const { state, line } = signerWords(signer, { serviceHistory: { state: 'not-needed' } }, chain, you)
  return { state, line }
}

/** Why there is no answer, in one sentence; `retry`: checking again may answer; `failed`: a
 * failure (in the danger text), not an answer that the check can't give here. */
export function failureWords(e: unknown, chain: number): { text: string; retry: boolean; failed: boolean } {
  const name = chainName(chain)
  if (!(e instanceof SafeCheckError)) return { text: TEXTS.failure.other, retry: true, failed: true }
  switch (e.code) {
    case 'unsupported-network':
    case 'no-contract':
    case 'not-a-safe':
      return { text: TEXTS.failure[e.code](name), retry: false, failed: false }
    case 'wrong-chain':
      return { text: TEXTS.failure['wrong-chain'](name), retry: false, failed: true }
    case 'rpc':
      return { text: TEXTS.failure.rpc(e.reason ?? 'other'), retry: true, failed: true }
  }
}

/** Where a change the check names starts, on a screen where this browser can sign it. */
export interface CheckActions {
  /** replacing `key`, the first of `among` the check would replace, with a hash-based signer */
  replace(key: Address, among: Address[]): void
  /** raising the threshold to `to` */
  raise(to: number): void
}

const GLYPH = { protected: 'state-yes', danger: 'state-no', pending: 'state-part', unknown: 'state-unknown' } as const
const BANDS = 5

/** Where the check is: reading (each read, the first and each "Check again"), read, or failed
 * (`retry`: it shows "Check again"). */
export type CheckState = { kind: 'reading' } | { kind: 'read'; result: SafeSigners } | { kind: 'failed'; retry: boolean }

/** The check while it reads, saying `what`. */
export const checkReading = (what: string) => (
  <section class="safe-check" aria-label="Quantum check" data-testid="safe-check" data-state="reading">
    <p class="safe-check__reading" role="status">
      <span class="bands bands--small bands--loading" aria-hidden="true">
        {Array.from({ length: BANDS }, (_, i) => (
          <span key={i} class="band" />
        ))}
      </span>
      <span>{what}…</span>
    </p>
  </section>
)

/** The check with no answer: why, and "Check again" (`again`) where that may give one. */
export function checkFailed(e: unknown, chain: number, again: () => void) {
  const f = failureWords(e, chain)
  return (
    <section class="safe-check" aria-label="Quantum check" data-testid="safe-check" data-state="failed" data-code={e instanceof SafeCheckError ? e.code : 'other'}>
      <p class={f.failed ? 'safe-check__error' : 't-muted'} role={f.failed ? 'alert' : undefined} data-testid="safe-check-failure">
        {f.text}
      </p>
      {f.retry && (
        <button type="button" class="btn btn--secondary" data-testid="safe-check-again" onClick={again}>
          {TEXTS.checkAgain}
        </button>
      )}
    </section>
  )
}

/** What the check found of an address that isn't a Safe (design/components.css, 63): the line a
 * signer's row would have, as the heading, and its reason under it, open, as there is nothing else
 * to read. */
export function AccountView(props: { check: Extract<AddressCheck, { kind: 'account' }>; you?: Address }) {
  const { state, line } = accountWords(props.check, props.you)
  return (
    <section class="safe-check" aria-label="Quantum check" data-testid="account-check" data-state={state}>
      <h2 class="safe-check__verdict" data-testid="account-check-line">
        <span class="safe-check__label">{TEXTS.label}</span>{' '}
        <span class={`state-mark state-mark--${state}`}>
          <Glyph id={GLYPH[state]} />
          {line.text}
        </span>
      </h2>
      <p data-testid="account-check-why">{line.tip}</p>
    </section>
  )
}

/** Reads the Safe's signers and shows the check. `you`: the member's Winterlock signer. `act`: the
 * way forward as buttons that start the change here; without it none, the change being the Safe's
 * other signers' to make and the screen's own call to action the way on, the verdict's tip saying
 * it (design/components.css, 37). `onRead`: called with each result the check has read, so the
 * screen it is on reads the chain and Safe's service once. `onState`: called as each read starts,
 * is read or fails, for a screen whose words wait on the check. `modulesSaid`: the screen says the
 * Safe has a module itself (joining's refusal), so the note under the verdict is left out. `kinds`:
 * what the wallet's own read says each signer is, a label for a contract the check can't tell.
 * `book`: the signers named from the address book, and named there from their rows (CheckView).
 * `signs`: the wallet signs for this Safe, said on the member's own row (CheckView). */
export function SafeCheck(props: { chain: number; safe: Address; you?: Address; act?: CheckActions; onRead?: (r: SafeSigners) => void; onState?: (s: CheckState) => void; modulesSaid?: boolean; kinds?: SignerKinds; book?: SignerBook; signs?: boolean }) {
  const { env } = useApp()
  const [result, setResult] = useState<SafeSigners | null>(null)
  const [failure, setFailure] = useState<{ e: unknown } | null>(null)
  const [round, setRound] = useState(0)
  useEffect(() => {
    let live = true
    setResult(null)
    setFailure(null)
    props.onState?.({ kind: 'reading' })
    checkSafeSigners(props.chain, props.safe, { db: env.db, you: props.you }).then(
      (r) => {
        if (!live) return
        setResult(r)
        props.onRead?.(r)
        props.onState?.({ kind: 'read', result: r })
      },
      (e) => {
        if (!live) return
        setFailure({ e })
        props.onState?.({ kind: 'failed', retry: failureWords(e, props.chain).retry })
      },
    )
    return () => {
      live = false
    }
  }, [props.chain, props.safe, props.you, round])

  if (failure) return checkFailed(failure.e, props.chain, () => setRound(round + 1))
  if (!result) return checkReading(TEXTS.reading)
  return <CheckView result={result} you={props.you} act={props.act} modulesSaid={props.modulesSaid} kinds={props.kinds} book={props.book} signs={props.signs} />
}

/** The address book from the check's rows, on Adding a Safe (design/components.css, 55): `name`,
 * what the person's own accounts or the address book call a signer, null where nothing does; `save`,
 * a signer saved under `name` (`contract`: tagged as a contract), or the look-alikes of addresses already known while not `anyway` (lib/recipients.ts,
 * saveToBook); `said`, the last save's words for a screen reader. */
export interface SignerBook {
  name: (a: Address) => string | null
  save: (a: Address, name: string, anyway: boolean, contract: boolean) => Promise<{ entry: BookEntry } | { alike: (Known & LookAlike)[] }>
  said: string
}

/** Whether the check read code at a signer's address, so the address book tags it as a contract; a
 * key with an EIP-7702 delegation stays a key. */
const isContract = (s: Signer) => s.kind !== 'key' && s.kind !== 'undeployed' && s.kind !== 'unknown'

/** The check as read: the threshold, each signer's row, the verdict, the way forward where `act`
 * starts it, and a module's note. `book`: each signer's name from the address book before its short
 * address, "You" before the member's own, and for one nothing names Send's "Add to address book"
 * under its line (BookOffer). `signs`: "You can sign" with the amber key on the member's own row,
 * where the screen knows the wallet signs for a Safe set up as this one (Max, 23 Dec, Q395). */
export function CheckView(props: { result: SafeSigners; you?: Address; act?: CheckActions; modulesSaid?: boolean; kinds?: SignerKinds; book?: SignerBook; signs?: boolean }) {
  const { result, book } = props
  const w = checkWords(result, { you: props.you, kinds: props.kinds })
  const replace = w.way?.replace
  const raise = w.way?.raise
  return (
    <section class="safe-check" aria-label="Quantum check" data-testid="safe-check" data-state="read" data-verdict={w.verdict.kind}>
      <p class="safe-check__threshold" data-testid="safe-check-threshold" data-threshold={result.threshold} data-signers={result.signers.length}>
        <span class="safe-check__numerals">
          {result.threshold} <span class="safe-check__of">of</span> {result.signers.length}
        </span>{' '}
        <span class="safe-check__needs">{w.needs}</span>
      </p>
      <ul class="safe-check__signers">
        {w.signers.map((s, i) => {
          const name = s.you ? TEXTS.you : (book?.name(s.address) ?? null)
          return (
            <li key={s.address} class="safe-check__signer" data-state={s.state} data-testid="safe-check-signer" data-address={s.address} data-you={s.you ? '' : undefined}>
              {/* the cue only where the check read that it signs with hash-based keys: its line says so in words */}
              <AddrPic address={s.address} hash={signsHashBased(result.signers[i])} />
              <span class="safe-check__who">
                {book && name ? (
                  <>
                    <span class="safe-check__name" data-testid="safe-check-name">
                      {name}
                    </span>{' '}
                    <ShortAddr value={s.address} />
                  </>
                ) : s.you ? (
                  TEXTS.you
                ) : (
                  <ShortAddr value={s.address} />
                )}
                {s.you && props.signs && <SignKey signs />}
                {s.toReplace && (
                  <span class="safe-check__tag" data-testid="safe-check-to-replace">
                    {TEXTS.toReplace}
                  </span>
                )}
              </span>
              <span class={`state-mark state-mark--${s.state}`}>
                <Glyph id={GLYPH[s.state]} />
                {s.line.tip ? <Term tip={s.line.tip}>{s.line.text}</Term> : s.line.text}
              </span>
              {book && !name && <BookOffer address={s.address} contract={isContract(result.signers[i])} book={book} />}
            </li>
          )
        })}
      </ul>
      {book && (
        <span class="sr-only" aria-live="polite" data-testid="safe-check-book-said">
          {book.said}
        </span>
      )}
      <h2 class="safe-check__verdict" data-verdict={w.verdict.kind} data-testid="safe-check-verdict">
        <span class="safe-check__label">{TEXTS.label}</span> <Term tip={w.verdict.tip}>{w.verdict.title}</Term>
      </h2>
      {replace && props.act && (
        <div class="safe-check__way">
          <button type="button" class="btn btn--primary safe-check__replace" data-testid="safe-check-replace" onClick={() => props.act!.replace(replace.first, replace.among)}>
            {replace.text}
          </button>
          {raise && (
            <button type="button" class="btn btn--quiet safe-check__raise" data-testid="safe-check-raise" onClick={() => props.act!.raise(raise.to)}>
              {raise.text}
            </button>
          )}
        </div>
      )}
      {w.warning && !props.modulesSaid && (
        <div class="note note--pending" data-testid="safe-check-modules">
          <p>{w.warning}</p>
        </div>
      )}
    </section>
  )
}

/** "Add to address book" under a signer's line (design/components.css, 55): Send's hint, which opens
 * Send's naming step (recipients.tsx, BookNaming) in its place for the signer's address: the name
 * field, Save, and the cross that cancels it, as Escape does, focus back on the hint. Saved
 * (`book.save`), the row names the signer and the hint is gone; a look-alike of an address already
 * known shows its warning and a hold to save it anyway, as under Send's "To". The hint and the name
 * field say which signer they are for: a check has several. */
function BookOffer(props: { address: Address; contract: boolean; book: SignerBook }) {
  const of = shortAddress(props.address)
  const [naming, setNaming] = useState(false)
  const [name, setName] = useState('')
  const [alike, setAlike] = useState<(Known & LookAlike)[] | null>(null)
  const [error, setError] = useState<string | null>(null)
  const field = useRef<HTMLInputElement>(null)
  // the hint, which takes focus back where the naming step is cancelled
  const hint = useRef<HTMLButtonElement>(null)
  const cancelled = useRef(false)
  useEffect(() => {
    if (naming) field.current?.focus()
    else if (cancelled.current) hint.current?.focus()
    cancelled.current = false
  }, [naming])

  function cancel() {
    cancelled.current = true
    setNaming(false)
    setName('')
    setAlike(null)
    setError(null)
  }

  async function save(anyway: boolean) {
    if (!bookName(name)) return
    try {
      const got = await props.book.save(props.address, name, anyway, props.contract)
      if ('alike' in got) return setAlike(got.alike)
      setNaming(false)
      setAlike(null)
      setError(null)
    } catch (e) {
      setError(short(e))
    }
  }

  return (
    <div class="safe-check__book" data-testid="safe-check-book" data-address={props.address}>
      {naming ? (
        <BookNaming
          of={of}
          name={name}
          onName={(n) => {
            setName(n)
            setAlike(null)
          }}
          onSave={() => void save(false)}
          onCancel={cancel}
          alike={!!alike}
          fieldRef={field}
        />
      ) : (
        <button ref={hint} type="button" class="to-hint" aria-label={`${BOOK_TEXTS.hint}: ${of}`} data-testid="safe-check-book-hint" onClick={() => setNaming(true)}>
          <svg class="to-hint__icon" aria-hidden="true" focusable="false">
            <use href={icon('addr-book')} />
          </svg>
          <span class="to-hint__words">{BOOK_TEXTS.hint}</span>
        </button>
      )}
      {/* the warning above the hold that answers it, as under Send's "To" */}
      {naming &&
        alike?.map((k) => (
          <div key={k.address} class="error t-small" data-testid="safe-check-book-alike" data-address={k.address}>
            <p>{BOOK_CHECK_TEXTS.bookLookAlike(k.label, howAlike(k))}</p>
            <Compare a={props.address} aLabel="New" b={k.address} bLabel="Known" />
          </div>
        ))}
      {naming && alike && <HoldButton label={BOOK_TEXTS.saveAnyway} tone="danger" testid="safe-check-book-save-anyway" onDone={() => save(true)} />}
      <ErrorLine error={error} />
    </div>
  )
}

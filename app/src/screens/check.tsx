// Check, the account menu's second row (design/components.css, 63; Max, 21 Dec, #373: "A check
// should be the second option in the address bar menu: checking addresses and Safes, and give a path
// to Safe migration."): one field for an address or a Safe, by its address or its QR code as Add a
// Safe has it (join.tsx); then what the check says of it: a Safe's check (safe-check.tsx,
// CheckView), any other address as one signer (AccountView). Under a Safe's check, the way to move
// it to Winterlock in three steps, each leading to what the wallet has: your signer's address to
// add, Add a Safe, and which signers to replace. Where the Safe stands is read from the chain
// (lib/migrate.ts), and nothing it doesn't show is called done. These screens only read: they sign
// and send nothing.

import type { ComponentChildren } from 'preact'
import { useEffect, useId, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { COPY_TEXTS, TEXTS as MENU } from '../lib/account-menu'
import { cameFrom, wayBack } from '../lib/came-from'
import { short } from '../lib/chain'
import { answerOf } from '../lib/exposure'
import { type Migration, migration } from '../lib/migrate'
import { type AddressCheck, type SafeSigners, checkAnyAddress } from '../lib/safe-check'
import { type SetupRefusal, setupRefusal } from '../lib/safe-settings'
import { updateSafe } from '../lib/safe-list'
import { isSoloSafe } from '../lib/solo'
import { AddrBlocks, AddrPic, ErrorLine, Glyph, NetworkMarks, Screen, ShortAddr, go, useCopy } from '../ui'
import { useSafeSettings } from './guards'
import { JOIN_TEXTS, type JoinPort, type JoinRead, Refused, ScanScreen, joinRoute } from './join'
import { useMissing } from './name-field'
import { SafeField, readAddress } from './safe-ask'
import { AccountView, TEXTS as CHECK, CheckView, checkFailed, checkReading } from './safe-check'
import { useJoinedSafes } from './switcher'

/** Every sentence of these screens but the check's own (safe-check.tsx, TEXTS). */
export const CHECK_TEXTS = {
  title: MENU.check,
  lead: 'See which keys can sign for an address or a Safe, and whether they’re designed to resist quantum computers. It only reads: nothing is signed or sent.',
  field: 'Address or Safe',
  /** in its place where Check is tapped with nothing typed */
  fieldEmpty: 'Enter an address or a Safe',
  reading: 'Checking the address',
  move: 'Move this Safe to Winterlock',
  next: 'Next',
  done: 'Done',
  add: {
    title: 'Add your Winterlock signer',
    how: (t: number) => `In Safe’s app, add this address as a signer and keep the threshold at ${t}.`,
    /** what the first step changes, and what it doesn't: `t` of `n` before it */
    changes: (t: number, n: number) => `The Safe goes from ${t} of ${n} to ${t} of ${n + 1}. ${n === 1 ? 'The signer it has now can' : 'The signers it has now can'} still sign without yours, so this step alone doesn’t protect it.`,
    done: (n: number) => (n === 1 ? 'It’s the Safe’s only signer.' : `It’s one of the Safe’s ${n} signers.`),
    /** the same while the old signers reach the threshold on their own */
    alone: (old: number) => `The old ${old === 1 ? 'signer can' : 'signers can'} still sign without it, so this alone doesn’t protect the Safe.`,
  },
  try: {
    title: 'Add the Safe here and try it',
    how: 'Make a small payment from it with your Winterlock signer. Your old wallet keeps working.',
    /** once the old signers are replaced */
    after: 'Pay from it with your Winterlock signer.',
    open: 'Open the Safe',
  },
  replace: {
    /** one old signer, or several */
    title: (old: number) => (old === 1 ? 'Replace the old signer' : 'Replace the old signers'),
    /** what the step means, before it is taken: this wallet signs no change of a shared Safe's
     * signers or threshold (lib/takeover.ts, teamSelfCall) */
    locks: (old: number) => `This locks your signers: the old ${old === 1 ? 'signer' : 'signers'} can’t change them anymore. Add every signer in Safe’s app first: the Winterlock Wallet can’t yet.`,
    /** the one old signer, named between the two */
    one: ['Once you’re confident, remove', ', or replace it with another Winterlock signer.'] as const,
    many: (t: number) => `Once you’re confident, remove old signers, or replace them with other Winterlock signers, until ${t === 1 ? 'none is' : `fewer than ${t} are`} left.`,
    where: (t: number) => `Do it in Safe’s app, and keep the threshold at ${t}.`,
    done: (left: number) => (left === 0 ? 'The Safe has no old signer left.' : `The old ${left === 1 ? 'signer' : 'signers'} left can’t reach the threshold on their own.`),
  },
}

export const checkRoute = (chain: number, address: Address) => `/check/${chain}/${address}`

/** The address or Safe to check; what isn't an address says so in the field's label, as on Add a
 * Safe (safe-ask.tsx, SafeField), and goes nowhere. */
function AskScreen(props: { port: JoinPort }) {
  const T = CHECK_TEXTS
  const { port } = props
  const [draft, setDraft] = useState('')
  const need = useMissing()
  const [wrong, setWrong] = useState('')
  // what is typed or scanned from here comes back here
  useEffect(() => cameFrom('check', '/check'), [])
  return (
    <Screen title={T.title} back="/" testid="check-ask">
      <p>{T.lead}</p>
      <SafeField
        label={T.field}
        draft={draft}
        onDraft={setDraft}
        named={false}
        need={need}
        wrong={wrong}
        onCheck={(e) => {
          e.preventDefault()
          const read = readAddress(draft, T.fieldEmpty)
          if ('address' in read) return go(checkRoute(port.chain, read.address))
          setWrong(read.wrong)
          need.flag(false)
        }}
      />
      {port.scanned && (
        <a class="btn btn--quiet" href="#/check/scan" data-testid="check-scan">
          {JOIN_TEXTS.scan}
        </a>
      )}
    </Screen>
  )
}

/** The address, its network, and what the check says of it; under a Safe's, the way to move it. Its
 * back control leads to where it was opened from (lib/came-from.ts). A Safe of the member's list keeps
 * the answer, for the menu's "This Safe" (lib/exposure.ts). */
function ResultScreen(props: { chain: number; address: Address; owner: Address; port: JoinPort }) {
  const { chain, address, owner, port } = props
  const { env } = useApp()
  const [found, setFound] = useState<AddressCheck | null>(null)
  const [failure, setFailure] = useState<{ e: unknown } | null>(null)
  const [round, setRound] = useState(0)
  const [back] = useState(() => wayBack('check'))
  // the wallet's own read of a Safe: what its signers are, and why it can't be added
  const [own, setOwn] = useState<JoinRead | { failed: string } | undefined>(undefined)
  useEffect(() => {
    let live = true
    setFound(null)
    setFailure(null)
    setOwn(undefined)
    checkAnyAddress(chain, address, { db: env.db, you: owner }).then(
      (r) => {
        if (r.kind === 'safe' && !isSoloSafe(address, owner)) updateSafe(env.db, chain, address, { exposure: answerOf(r.result) }).catch(() => {})
        if (!live) return
        setFound(r)
        if (r.kind === 'safe')
          port.read?.(env, chain, address).then(
            (j) => live && setOwn(j),
            (e) => live && setOwn({ failed: short(e) }),
          )
      },
      (e) => live && setFailure({ e }),
    )
    return () => {
      live = false
    }
  }, [chain, address, owner, round])
  const read = own && !('failed' in own) ? own : undefined
  const kinds = read?.kinds ?? port.kinds?.[address.toLowerCase()]
  const again = () => setRound(round + 1)
  return (
    <Screen title={CHECK_TEXTS.title} back={back} testid="check-result" data={{ found: found?.kind ?? '' }}>
      <div class="addr-pic-row" data-testid="check-address">
        <AddrPic address={address} size={32} />
        <AddrBlocks value={address} testid="check-address-blocks" />
      </div>
      <p class="net-line t-small" data-testid="check-on">
        <NetworkMarks chains={[chain]} firstOnTop />
        {JOIN_TEXTS.on([chain])}
      </p>
      {failure ? (
        checkFailed(failure.e, chain, again)
      ) : !found ? (
        checkReading(CHECK_TEXTS.reading)
      ) : found.kind === 'account' ? (
        <AccountView check={found} you={owner} />
      ) : (
        <>
          <CheckView result={found.result} you={owner} kinds={kinds} />
          {own && 'failed' in own && <ReadFailed error={own.failed} again={again} />}
          {/* your own wallet has nowhere to move to */}
          {!isSoloSafe(address, owner) && <MovePath result={found.result} owner={owner} port={port} read={read} again={again} />}
        </>
      )}
    </Screen>
  )
}

/** What the way to move the Safe needs to read, and couldn't: why, and "Check again". */
const ReadFailed = (props: { error: string; again: () => void }) => (
  <>
    <ErrorLine error={props.error} />
    <button type="button" class="btn btn--secondary" data-testid="check-again" onClick={props.again}>
      {CHECK.checkAgain}
    </button>
  </>
)

/** The way to move the Safe `result` to Winterlock signers, once why it can't be added is read: the
 * wallet's own read decides (`read`), or on the play page its settings, as on Add a Safe's screen;
 * a Safe it can't add says why in place of the steps. */
function MovePath(props: { result: SafeSigners; owner: Address; port: JoinPort; read?: JoinRead; again: () => void }) {
  const { result, owner, port, read } = props
  const { chain, safe } = result
  const settings = useSafeSettings(chain, safe)
  const kinds = read?.kinds ?? port.kinds?.[safe.toLowerCase()]
  const m = migration(result, owner, kinds)
  if (!m) return null
  const known = port.read ? !!read : !settings.error && !!settings.s
  const refused = !known ? undefined : port.read ? read?.refused : (setupRefusal(settings.s!) ?? (result.modules > 0 ? 'module' : undefined))
  return (
    <>
      {!port.read && settings.error && <ReadFailed error={settings.error} again={props.again} />}
      {known && <MoveSteps result={result} owner={owner} port={port} at={m} refused={refused} />}
      {/* the refusal's line said as it shows, as on Add a Safe's screen (join.tsx): the live region
          is there before the refusal is read */}
      <p class="sr-only" aria-live="polite" data-testid="join-refused-said">
        {refused ? JOIN_TEXTS.refused[refused][0] : ''}
      </p>
    </>
  )
}

/** The three steps, each with where it stands. */
export function MoveSteps(props: { result: SafeSigners; owner: Address; port: JoinPort; at: Migration; refused?: SetupRefusal }) {
  const T = CHECK_TEXTS
  const { result, owner, port, at, refused } = props
  const { env } = useApp()
  const { chain, safe, threshold } = result
  const n = result.signers.length
  const id = useId()
  const listed = useJoinedSafes()?.some((s) => s.chain === chain && isAddressEqual(s.safe, safe))
  // a Safe only watched is listed too, without this browser's payment key: Add a Safe makes it
  const [keyed, setKeyed] = useState(!port.keyed)
  useEffect(() => {
    let live = true
    port.keyed?.(env, chain, safe).then(
      (k) => live && setKeyed(k),
      () => {},
    )
    return () => {
      live = false
    }
  }, [chain, safe])
  const opens = listed && keyed
  const [copied, copy] = useCopy(owner)
  const old = at.old.length
  return (
    <section class="migrate" aria-labelledby={id} data-testid="check-move">
      <h2 class="join__head" id={id}>
        {T.move}
      </h2>
      {refused ? (
        <Refused why={refused} />
      ) : (
        <ol class="step-list">
          <Step title={T.add.title} state={at.added ? 'done' : 'next'} testid="move-add">
            {at.added ? (
              <p>
                {T.add.done(n)}
                {!at.replaced && ` ${T.add.alone(old)}`}
              </p>
            ) : (
              <>
                <p>{T.add.how(threshold)}</p>
                <AddrBlocks value={owner} testid="move-your-address" />
                <button type="button" class="btn btn--secondary" data-testid="move-copy" onClick={copy}>
                  {copied ? COPY_TEXTS.copied : COPY_TEXTS.copy}
                </button>
                <p>{T.add.changes(threshold, n)}</p>
              </>
            )}
          </Step>
          <Step title={T.try.title} state={at.added && !at.replaced ? 'next' : undefined} testid="move-try">
            <p>{at.replaced ? T.try.after : T.try.how}</p>
            {at.added && (
              <a class="btn btn--secondary" href={`#${opens ? `/safe/${chain}/${safe}` : joinRoute(chain, safe)}`} data-testid="move-open" onClick={() => cameFrom('join')}>
                {opens ? T.try.open : JOIN_TEXTS.use}
              </a>
            )}
          </Step>
          <Step title={T.replace.title(old)} state={at.replaced ? 'done' : undefined} testid="move-replace">
            {at.replaced ? (
              <p>{T.replace.done(old)}</p>
            ) : (
              <>
                <p data-testid="move-locks">{T.replace.locks(old)}</p>
                <p>
                  {old === 1 ? (
                    <>
                      {T.replace.one[0]} <ShortAddr value={at.old[0]} />
                      {T.replace.one[1]}
                    </>
                  ) : (
                    T.replace.many(threshold)
                  )}
                </p>
                <p>{T.replace.where(threshold)}</p>
              </>
            )}
          </Step>
        </ol>
      )}
      <span class="sr-only" aria-live="polite">
        {copied ? COPY_TEXTS.copied : ''}
      </span>
    </section>
  )
}

/** A step: its title, "Done" where the chain shows it, "Next" on the one to take now, and what it
 * asks. */
function Step(props: { title: string; state?: 'done' | 'next'; testid: string; children: ComponentChildren }) {
  const { state } = props
  return (
    <li aria-current={state === 'next' ? 'step' : undefined} data-testid={props.testid} data-state={state}>
      <div class="migrate__step">
        <h3 class="migrate__title">{props.title}</h3>
        {state && (
          <span class={`state-mark state-mark--${state === 'done' ? 'protected' : 'pending'}`}>
            <Glyph id={state === 'done' ? 'state-yes' : 'state-part'} />
            {CHECK_TEXTS[state]}
          </span>
        )}
      </div>
      {props.children}
    </li>
  )
}

/** The screen a /check… route opens: the field; the catalog's scan; an address and what the check
 * says of it. */
export function CheckPage(props: { p: string[]; owner: string; port: JoinPort }) {
  const [, at, address] = props.p
  const { port } = props
  if (at === 'scan' && port.scanned) return <ScanScreen to={checkRoute(port.chain, port.scanned)} back="/check" />
  if (!at || !address || !isAddress(address)) return <AskScreen port={port} />
  return <ResultScreen chain={Number(at)} address={getAddress(address)} owner={getAddress(props.owner)} port={port} />
}

// Joining a Safe with this browser's key under an AdminOwner (lib/admin-join.ts): the Safe's owners
// add the member's owner; then this browser makes a key tree for the Safe, and the relayer sets the
// owner up on the chain and enrols the tree, paid back by the Safe's next transaction through it.
// #/join/{safe}/{chain} names the chain (Find your Safes does); #/join/{safe} is on the first
// enabled chain, or on the one the member picks where more than one is on. Once a Safe is named
// and read, the screen leads with it (its picture, chain and address), the address field and
// "Check" folded away under the screen's call to action (design/components.css, 37); setting up
// this browser is the main action; once joined, opening the Safe is, and the Safe is the chosen one
// (lib/current.ts), so the next screen's switcher names it (none stands on the join screens:
// lib/account-menu.ts, switcherShown).
// The title follows: joining, then joined. Before a team's Safe is joined, the Safe check
// (safe-check.tsx) says whether its signers are quantum-protected. The chain's errors are shown as
// known reasons (lib/rpc-errors.ts), never in the endpoint's own words.

import { hasVerifiedQuorum, QUORUM_WORDS } from '../lib/signing-quorum'
import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type JoinState, addSafe, askToJoin, joinState, setupUnderWay } from '../lib/admin-join'
import { ctxFor } from '../lib/chain'
import { type ChainConfig, chainById, enabledChains } from '../lib/chains'
import { chooseSafe } from '../lib/current'
import { TREE_HEIGHT } from '../lib/flows'
import { type ChainOffer, chainOffer, relayerUrl } from '../lib/relayer'
import { chainTrouble, plainErrors } from '../lib/rpc-errors'
import { allDefault } from '../lib/safe-settings'
import { isSoloSafe } from '../lib/solo'
import { accountName } from '../lib/wallet-view'
import { fmtBalance } from '../lib/safe'
import { AddrPic, ErrorLine, Explorer, Glyph, Panel, Progress, Screen, ShortAddr, Term, go, useAction } from '../ui'
import { useAdminDevice } from './admin'
import { SafeSettingsView, useSafeSettings } from './guards'
import { ChainPicker, NoSafeApp } from './l2'
import { OwnerAddress, setupSteps } from './setup'
import { type CheckState, SafeCheck, checkWords } from './safe-check'
import type { SafeSigners } from '../lib/safe-check'
import { useSafeNames } from './switcher'

const POLL_MS = { listed: 15_000, setup: 5_000 }

/** The transactions a new key tree covers. */
const LEAVES = 2 ** (TREE_HEIGHT - 1)

const TEXTS = {
  /** the main line before the setup (join-keys); `whose`: "this Safe’s" or "your wallet’s" */
  makesKeys: (whose: string) => `This browser makes its keys for ${whose} next ${LEAVES} transactions.`,
  /** under Details (join-details) */
  keysDetail: (whose: string, chain: string) =>
    `The keys are one-time keys, two for each of ${whose} next ${LEAVES} nonces, so that a transaction can be replaced or cancelled once, in a key tree. The relayer then sets up your Winterlock signer on ${chain} and enrols the tree, so that your Winterlock signer accepts this browser’s signatures there.`,
  /** what the setup costs (join-cost): one line, its sentence in a tip. Free where the relayer's
   * setups are; else paid back later, from the Safe's ETH */
  freeLine: (chain: string) => `The setup is free on ${chain}`,
  freeTip: (chain: string, it: string) => `On ${chain} setups are free: the relayer pays for them, and ${it} pays nothing back and needs no ETH for one.`,
  grantWallet: (usdc: string) => ` Your wallet’s first setup also gives it ${usdc} test USDC, once for each signer, while the relayer’s supply lasts.`,
  grantSafe: (usdc: string) => ` A Safe’s first setup also gives it ${usdc} test USDC, once for each Safe and signer, while the relayer has some.`,
  paidLine: 'Paid back later',
  paidTip: (It: string) => `The relayer pays for this first setup. ${It} pays it back with its next transaction through the relayer. ${It} needs at least 0.001 ETH for that.`,
  needs: (it: string) => `: ${it} needs at least 0.001 ETH`,
  /** after the 0.001 ETH it needs (join-cost) */
  holds: (eth: string) => ` and holds ${eth} ETH now`,
  /** a Safe that doesn't list the owner yet (join-state "not-listed"): its title, the owner's
   * address under it, and what the Safe's signers do, in a tip */
  notListed: 'You’re not a signer of this Safe yet',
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
  /** the ready panel's line while the check's rows don't show "You": its result not read, or none */
  listed: 'Your Winterlock signer is a signer of this Safe.',
  compare: 'Compare the first and last 8 characters',
  compareWith: 'with the ones you wrote down.',
  looksAgain: 'This page looks again every 15 seconds.',
  /** once joined (join-tree) */
  joined: (count: number, whose: string) => `Its keys are enough for ${count} of ${whose} transactions.`,
  /** under Details once joined */
  joinedDetail: (whose: string, from: number, to: number) => `Its key tree covers ${whose} nonces ${from} to ${to}.`,
  details: 'Details',
  /** the setup's button: the offline phone where it holds the keys (#109), else this browser */
  setUp: (phone: boolean, it: string) => `Set up ${phone ? 'your phone' : 'this browser'} for ${it}`,
  /** the screen's title, by where the join is (a team's Safe, or the member's own wallet) */
  title: {
    safe: { join: 'Join a Safe', joining: 'Joining the Safe', joined: 'Safe joined' },
    wallet: { join: 'Keys for your wallet', joining: 'Making keys for your wallet', joined: 'Your wallet’s keys are made' },
  },
  /** the Safe named, at the top once read (join-target): a team's Safe by the name the member gave
   * it, else "Safe" (lib/wallet-view.ts, accountName, #145); the member's own wallet has no row */
  /** the fold over the address field once a Safe is read (join-another), after the screen's call to
   * action: for a team's Safe, before and after the join; for the member's own wallet, both */
  another: { safe: 'Check another Safe', safeJoined: 'Join another Safe', wallet: 'Check another address' },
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

/** The Safe's address and Check: the screen's main action until a Safe is named, then secondary
 * (#116: never the browser's own button). */
export function SafeField(props: { label: string; draft: string; onDraft: (v: string) => void; named: boolean; onCheck: (e: Event) => void }) {
  return (
    <form class="actions" onSubmit={props.onCheck}>
      <label class="t-small" for="join-safe">
        {props.label}
      </label>
      <input class="input" id="join-safe" data-testid="join-safe-input" autocomplete="off" placeholder="0x…" value={props.draft} onInput={(e) => props.onDraft((e.target as HTMLInputElement).value)} />
      <button type="submit" class={props.named ? 'btn btn--secondary' : 'btn btn--primary'} data-testid="join-check">
        Check
      </button>
    </form>
  )
}

/** `first`: the first screen after a setup that came from the welcome's "I have a Safe": the
 * setup's step bar, its last step at hand. */
export function AdminJoin(props: { safe?: string; chain?: string; first?: boolean }) {
  const [picked, setPicked] = useState<number | null>(null)
  const chain = props.chain === undefined ? (enabledChains().find((c) => c.id === picked) ?? enabledChains()[0]) : enabledChains().find((c) => String(c.id) === props.chain)
  if (!chain)
    return (
      <Screen title="Join a Safe" back="/" testid="admin-join">
        <p class="error" data-testid="join-chain-unknown">
          This wallet doesn’t use chain {props.chain}.
        </p>
      </Screen>
    )
  return <JoinOn key={chain.id} safe={props.safe} chain={chain} pick={props.chain === undefined ? setPicked : undefined} first={props.first} />
}

/** `pick`: the member may pick the chain here (no chain in the path). */
function JoinOn(props: { safe?: string; chain: ChainConfig; pick?: (id: number) => void; first?: boolean }) {
  const { env } = useApp()
  const dev = useAdminDevice()
  const { chain } = props
  const [draft, setDraft] = useState(props.safe ?? '')
  const [safe, setSafe] = useState<Address | null>(props.safe && isAddress(props.safe) ? getAddress(props.safe) : null)
  const names = useSafeNames()
  const [state, setState] = useState<JoinState | null>(null)
  const [readError, setReadError] = useState<string | null>(null)
  const [relayer, setRelayer] = useState('')
  // the Safe's ETH, read with its state while it is ready to join: next to what the setup needs
  const [balance, setBalance] = useState<bigint | null>(null)
  const act = useAction()

  async function read(at: Address) {
    try {
      const ctx = await ctxFor(env.db, chain.id)
      const st = await joinState(env, dev, ctx, at)
      // The tree can appear on chain before the relayer has accounted for its setup.
      // Keep following an active setup until a first payment can be quoted. Opening an
      // already joined Safe later still works without contacting its original relayer.
      const pending = st.kind === 'joined' && state?.kind === 'setup'
        ? await setupUnderWay(env, chain.id, at)
        : null
      setState(pending ? { kind: 'setup', setup: pending } : st)
      if (st.kind === 'ready') ctx.client.getBalance({ address: at }).then(setBalance, () => setBalance(null))
      setReadError(null)
    } catch (e) {
      setReadError(chainTrouble(e))
    }
  }

  const [offer, setOffer] = useState<ChainOffer | null>(null)

  useEffect(() => {
    relayerUrl(env.db).then(setRelayer)
    chainOffer(env.db, chain.id)
      .then(setOffer)
      .catch(() => setOffer(null))
  }, [])

  // read on arrival, then again while something is under way elsewhere: the Safe's owners adding
  // the owner, or the relayer's setup
  useEffect(() => {
    if (!safe) return
    if (!state) {
      read(safe)
      return
    }
    const wait = state.kind === 'not-listed' ? POLL_MS.listed : state.kind === 'setup' && (state.setup.status === 'waiting' || state.setup.status === 'sent' || state.setup.status === 'included') ? POLL_MS.setup : 0
    if (!wait) return
    const t = setTimeout(() => read(safe), wait)
    return () => clearTimeout(t)
  }, [safe, state])

  function check(e: Event) {
    e.preventDefault()
    const v = draft.trim()
    if (!isAddress(v, { strict: false })) {
      setReadError('That isn’t an address.')
      return
    }
    setState(null)
    setSafe(getAddress(v))
    go(`/join/${getAddress(v)}/${chain.id}`)
  }

  async function ask() {
    const r = await act.run((step) => plainErrors(async () => askToJoin(env, dev, await ctxFor(env.db, chain.id), safe!, step)))
    if (r) setState({ kind: 'setup', setup: r })
  }

  // joined: the Safe is in the list and the chosen one, so the switcher names it at once
  const joined = state?.kind === 'joined'
  useEffect(() => {
    if (!joined || !safe) return
    addSafe(env.db, chain.id, safe, isSoloSafe(safe, getAddress(dev.owner)))
      .then(() => chooseSafe(env.db, chain.id, safe))
      .catch(() => {})
  }, [joined, safe])

  // the member's own Safe, their Winterlock Wallet (its screen links here without a key tree):
  // "your wallet" in the lines
  const wallet = !!safe && isSoloSafe(safe, getAddress(dev.owner))
  const device = dev.txDevice === 'phone' ? 'Your phone' : 'This browser'
  const it = wallet ? 'your wallet' : 'the Safe'
  const whose = wallet ? 'your wallet’s' : 'this Safe’s'

  // a team's Safe that doesn't list the owner yet: what its signers are asked to do with this
  // address, as the Safe check's way forward says (#136; joinAsk). Taken from the check's own result
  // (its onState), so the chain and Safe's service are read once; while it reads, or once it has
  // failed, no ask (#153). Your wallet has no check: adding is its ask.
  const [signersAsk, setSignersAsk] = useState<AskState>({ kind: 'reading' })
  // whether the check's rows show the member's signer as "You"; until they do, the ready panel says
  // the Safe lists it
  const [checked, setChecked] = useState<SafeSigners | null>(null)
  const verified = !!checked && checked.chain === chain.id && checked.safe === safe && !readError &&
    (state?.kind === 'not-listed' || state?.kind === 'ready') && hasVerifiedQuorum(checked)
  const [youShown, setYouShown] = useState(false)
  useEffect(() => {
    setSignersAsk({ kind: 'reading' })
    setYouShown(false)
  }, [safe])
  function onCheck(s: CheckState) {
    setChecked(s.kind === 'read' ? s.result : null)
    setSignersAsk(askState(s))
    if (s.kind === 'read') setYouShown(s.result.signers.some((x) => isAddressEqual(x.address, getAddress(dev.owner))))
  }

  // where the join is, for the title: joining once the relayer has it, joined once the chain says so
  const stage = state?.kind === 'joined' ? 'joined' : state?.kind === 'setup' ? 'joining' : 'join'
  // a Safe named and not refused: the screen leads with it, the field folded away under it
  const named = !!safe && !readError
  const form = <SafeField label={`${wallet ? 'Your wallet’s' : 'The Safe’s'} address on ${chain.name}`} draft={draft} onDraft={setDraft} named={!!safe} onCheck={check} />

  return (
    <Screen
      title={TEXTS.title[wallet ? 'wallet' : 'safe'][stage]}
      back="/"
      testid="admin-join"
      steps={props.first ? setupSteps('last', { intent: 'safe', newWords: dev.adminDevice === 'browser' && !dev.wordsMovedIn, companion: dev.txDevice === 'phone' }) : null}
    >
      {props.pick && <ChainPicker chains={enabledChains()} value={chain.id} onChange={props.pick} whose={wallet ? 'wallet' : 'safe'} />}
      {named ? (
        // a team's Safe: its own row, over its check with no rule under it, so its signers read as
        // its own (design/components.css, 37, .safe-check__safe); the member's own wallet takes
        // none: the title names it
        !wallet && (
          <ul class="list safe-check__safe">
            <li class="list-row" data-testid="join-target" data-safe={safe} data-chain={chain.id}>
              <AddrPic address={safe} hash={verified} />
              {verified && <span class="sr-only">{QUORUM_WORDS}</span>}
              <span class="list-row__main">
                <span class="list-row__title">{accountName(false, names(chain.id, safe))}</span>
                <span class="list-row__meta">
                  {chain.name} · <ShortAddr value={safe} />
                </span>
              </span>
            </li>
          </ul>
        )
      ) : (
        form
      )}
      {!wallet && <NoSafeApp chain={chain} />}
      <ErrorLine error={readError} />
      {readError && safe && state?.kind === 'setup' && (
        <button type="button" class="btn btn--secondary" onClick={() => read(safe)}>
          Check setup again
        </button>
      )}
      {safe && !state && !readError && <p class="t-muted">Reading {it}…</p>}
      {/* before joining a team's Safe: whether its signers are quantum-protected; read again once
          the Safe lists the member's signer */}
      {safe && !readError && !wallet && (state?.kind === 'not-listed' || state?.kind === 'ready') && <SafeCheck key={state.kind} chain={chain.id} safe={safe} you={getAddress(dev.owner)} onState={onCheck} />}
      {safe && state && (
        <div data-testid="join-state" data-state={state.kind === 'setup' ? `setup-${state.setup.status}` : state.kind}>
          {state.kind === 'not-listed' && (
            <Panel title={TEXTS.notListed}>
              <div class="addr-pic-row">
                <AddrPic address={dev.owner} size={32} />
                <OwnerAddress address={dev.owner} />
              </div>
              <SignersAsk ask={wallet ? { kind: 'add' } : signersAsk} safeApp={!!chain.safeApp} />
              <p class="t-muted t-small">{TEXTS.looksAgain}</p>
              <button type="button" class="btn btn--secondary" onClick={() => read(safe)}>
                Look again now
              </button>
            </Panel>
          )}
          {state.kind === 'removed' && (
            <Panel title={`${device}’s key isn’t in its slot`} tone="danger">
              <p>
                On {chain.name}, slot {dev.slot} no longer holds {device.toLowerCase()}’s key. {wallet ? 'It can’t be set up for your wallet there.' : 'It can’t join Safes there.'}
              </p>
            </Panel>
          )}
          {/* no title: the check's "You" row says it, or this line until the check shows one; for
              your wallet, the screen's title */}
          {state.kind === 'ready' && (
            <Panel>
              {!wallet && !youShown && <p data-testid="join-listed">{TEXTS.listed}</p>}
              <p class="t-muted t-small" data-testid="join-cost" data-balance={balance?.toString()}>
                {offer?.freeSetups ? (
                  <>
                    <Term tip={`${TEXTS.freeTip(chain.name, it)}${offer.grantUsdc ? (wallet ? TEXTS.grantWallet : TEXTS.grantSafe)(fmtBalance(offer.grantUsdc, 6)) : ''}`}>{TEXTS.freeLine(chain.name)}</Term>.
                  </>
                ) : (
                  <>
                    <Term tip={TEXTS.paidTip(wallet ? 'Your wallet' : 'The Safe')}>{TEXTS.paidLine}</Term>
                    {TEXTS.needs(it)}
                    {balance !== null && TEXTS.holds(fmtBalance(balance, 18))}.
                  </>
                )}
              </p>
              <button class="btn btn--primary" type="button" data-testid="join-ask" disabled={act.busy} onClick={ask}>
                {TEXTS.setUp(dev.txDevice === 'phone', it)}
              </button>
            </Panel>
          )}
          {state.kind === 'setup' && <SetupPanel state={state} explorer={chainById(chain.id).explorer} onAgain={ask} busy={act.busy} />}
          {state.kind === 'joined' && (
            <Panel title={dev.txDevice === 'phone' ? 'Your phone signs transactions' : wallet ? 'This browser signs for your wallet' : 'This browser signs for this Safe'} tone="ok">
              <p data-testid="join-tree" data-start={state.tree.start} data-end={state.tree.start + 2 ** (state.tree.height - 1) - 1}>
                {TEXTS.joined(2 ** (state.tree.height - 1), whose)}
              </p>
              <a class="btn btn--primary" href={`#/safe/${chain.id}/${safe}`} data-testid="open-safe">
                {wallet ? 'Open your wallet' : 'Open the Safe'}
              </a>
            </Panel>
          )}
        </div>
      )}
      {/* another Safe in place of this one: a way out, under the call to action */}
      {named && (
        <details class="disclosure disclosure--link safe-check__another" data-testid="join-another">
          <summary class="disclosure__summary">
            <span class="disclosure__link">{TEXTS.another[wallet ? 'wallet' : stage === 'joined' ? 'safeJoined' : 'safe']}</span>
          </summary>
          <div class="disclosure__body">{form}</div>
        </details>
      )}
      {safe && state && state.kind !== 'removed' && (
        <SettingsAndDetails
          chain={chain.id}
          safe={safe}
          lines={
            state.kind === 'ready' ? (
              <>
                <p class="t-small" data-testid="join-keys" data-count={LEAVES}>
                  {dev.txDevice === 'phone' ? `Your phone makes the next ${LEAVES} pairs of one-time keys.` : TEXTS.makesKeys(whose)}
                </p>
                <p class="t-muted t-small">
                  {dev.txDevice === 'phone' ? 'The phone keeps the keys and signs the public tree.' : TEXTS.keysDetail(whose, chain.name)} Relayer: <code>{relayer}</code>
                </p>
              </>
            ) : state.kind === 'joined' ? (
              <p class="t-muted t-small">{TEXTS.joinedDetail(whose, state.tree.start, state.tree.start + 2 ** (state.tree.height - 1) - 1)}</p>
            ) : null
          }
        />
      )}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
    </Screen>
  )
}

/** The Safe's modules, guard and fallback handler, read once: what isn't the default framed on the
 * screen, where it is never hidden; the default's line under Details, after the screen's own
 * technical lines (`lines`: the keys this browser makes, the tree once joined), as the Safe's home
 * has them. No Details while it would be empty. */
function SettingsAndDetails(props: { chain: number; safe: Address; lines: ComponentChildren }) {
  const read = useSafeSettings(props.chain, props.safe)
  const defaults = !read.error && !!read.s && allDefault(read.s)
  return (
    <>
      <SafeSettingsView chain={props.chain} safe={props.safe} read={read} framed part="rest" />
      {(!!props.lines || defaults) && (
        <details class="disclosure" data-testid="join-details">
          <summary class="disclosure__summary">{TEXTS.details}</summary>
          <div class="disclosure__body">
            {props.lines}
            <SafeSettingsView chain={props.chain} safe={props.safe} read={read} part="default" />
          </div>
        </details>
      )}
    </>
  )
}

function SetupPanel(props: { state: Extract<JoinState, { kind: 'setup' }>; explorer: string; onAgain: () => void; busy: boolean }) {
  const s = props.state.setup
  if (s.status === 'refused')
    return (
      <Panel title="The relayer didn’t set it up" tone="danger">
        <p data-testid="setup-reason">{s.reason}</p>
        <button class="btn btn--primary" type="button" data-testid="join-ask" disabled={props.busy} onClick={props.onAgain}>
          Ask again
        </button>
      </Panel>
    )
  return (
    <Panel title={s.status === 'included' ? 'Set up: reading the chain' : 'The relayer is setting up your Winterlock signer'}>
      <p>
        {s.status === 'waiting' && 'It sends the transaction shortly.'}
        {s.status === 'sent' && 'Its transaction is waiting to be included.'}
        {s.status === 'included' && 'Its transaction is included.'} {s.txHash && <Explorer base={props.explorer} tx={s.txHash} />}
      </p>
    </Panel>
  )
}

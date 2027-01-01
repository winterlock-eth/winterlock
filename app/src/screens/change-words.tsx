// New recovery words, from Security (lib/flat-words.ts): the words in use typed in, the new ones shown
// and checked, a review, then one transaction per network. A wallet on a phone does the same there,
// one request per network. What isn't finished shows on every screen and is finished here, where the
// networks are read again each time it opens. Neither set of words outlives this screen.
import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import type { Hex } from 'viem'
import { flatManagerSession } from '../core/flat-manager-client'
import { flatNetworkName, flatTestnets } from '../lib/flat-networks'
import { connectFlat } from '../lib/flat-owner'
import { orOwnAccount } from '../lib/flat-refusals'
import {
  type WordsNetwork, type WordsRead, WORDS_CHANGE_REFUSED, askPhoneWords, connectAll, handedOn, keyShort, makeWords, needsOld, ownWords, readWords, sendWords, signWords,
  standsAt, takeNewWords, takeOldWords, unfinishedWords, watchWords,
} from '../lib/flat-words'
import { relayerConfigured } from '../lib/own-send'
import type { Core } from '../lib/keylog'
import { type WordQuestion, wordCheck } from '../lib/word-check'
import { Chevron, ErrorLine, Glyph, HoldButton, Progress, Screen, ScreenFoot, type StepSpec, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { DEVICES, OtherKeysNote } from './devices'
import { OwnManage } from './own-manage'
import { WORD_TEXTS, WordCheckView, WordsView } from './recovery-words'
import { Fact, SECURITY_TEXTS } from './security'
import { TypedWords } from './words-ask'

export const CHANGE_WORDS = '/security/change-words'

const names = (chains: number[]) => chains.map(flatNetworkName).join(' and ')

/** Every sentence of these screens, in one place. */
export const CHANGE_WORDS_TEXTS = {
  title: 'Change your recovery words',
  half: 'Finish changing your words',
  lead: 'Your wallet gets 24 new words. After this, the old ones can’t manage it or pay from it.',
  stays: (guardian: boolean) => guardian ? 'Its address, its devices and its guardian stay as they are.' : 'Its address and its devices stay as they are.',
  phone: 'Your phone makes the new words and shows them only there. Then it approves each network, one code after another. Keep its app open until the last one, or it asks for both sets of words again.',
  // what a phone that was set up again asks to compare
  newest: (key: string) => `Your newest words have the key ${key}.`,
  key: (key: string) => `Its words have the key ${key}.`,
  // a change that isn't finished
  halfLead: (left: string) => `Your new words don’t work on ${left} yet. Your old words still manage your wallet there, so keep both.`,
  halfSecond: (left: string) => `On ${left}, your new words manage your wallet, but your old ones can still pay from it.`,
  networks: 'Networks',
  states: { absent: 'Not set up yet', old: 'Old words', half: 'Half done', new: 'New words' },
  created: 'This sets your wallet up there too, with the new words.',
  // neither the wallet's first words nor the newest: a change to others came in between
  earlier: 'Words from an earlier change manage it here. Only they can be replaced: type them, or your wallet keeps them here.',
  ready: 'Approved, not sent yet.',
  unread: 'Not read',
  start: 'Start',
  goOn: 'Go on',
  again: 'Try again',
  anew: 'Make other new words instead',
  reading: 'Reading your networks',
  steps: { old: 'Old words', new: 'New words', check: 'Check', review: 'Review' },
  oldTitle: 'The words you replace',
  oldLead: 'Type the 12 or 24 words that manage your wallet now, in order.',
  oldFirst: (left: string) => `Type your wallet’s first 12 or 24 words, in order. Only they can set it up on ${left}.`,
  newTitle: 'Your new words',
  newLead: 'Type the 24 new words you wrote down, in order.',
  next: 'Next',
  making: 'Making your new words',
  review: 'Review',
  replaces: 'Replaces',
  oldKeys: 'The keys of your old words',
  oldKeysNote: 'They can’t manage your wallet or pay from it on these networks after this',
  newKeys: 'New keys',
  newKeysNote: 'Made from your 24 new words: one manages your wallet, one pays from it',
  both: 'Your old words and your new words',
  newOnly: 'Your new words',
  hold: 'Hold to change your words',
  done: 'Your words are changed',
  doneLead: 'Your new words manage your wallet on every network. This browser kept neither the old ones nor the new.',
  // the first words still make the wallet's signer at this address where it doesn't exist
  keepOld: 'Keep your old words too, marked as old. On a network that Winterlock adds later, they can still open your wallet’s address.',
  keepFirst: 'Keep your wallet’s first words too. On a network that Winterlock adds later, they can still open your wallet’s address.',
  // a key put there with the old words outlives them
  check: 'Anyone with your old words could have added a device before this.',
  checkGo: 'Check your devices',
  unchecked: (left: string) => `Winterlock couldn’t check who else has a key on ${left}. Open your devices to check again.`,
  back: 'Back to Security',
  later: 'Finish later',
  strip: 'Your new words aren’t on every network yet',
  open: 'Finish',
}
const T = CHANGE_WORDS_TEXTS

/** After a network's change landed from the person's own account: the networks for the done
 * screen, or undefined where the change goes on. `unfinished`: the networks this browser still
 * keeps the change for. None kept means that the change is forgotten here: with its last network,
 * or in another view of the wallet, which may have finished it or made other new words. So it is
 * done only where every network's chain, as `now` read it, shows the new words `to`. */
export function ownDone(now: WordsRead, to: Hex | undefined, payment: Hex | undefined, unfinished: number[] | undefined): WordsNetwork[] | undefined {
  if (unfinished?.length || !to) return undefined
  const networks = standsAt(now, to, payment)
  return networks.some(n => n.state !== undefined && n.state !== 'new') ? undefined : networks
}

/** Whether the signed change of this network can go out from the person's own account: signed
 * requests wait for it, and the wallet is there (lib/flat-words.ts, ownWords). */
export const ownSendable = (n: WordsNetwork) => !!n.ready && (n.state === 'old' || n.state === 'half')

function Network({ n, created, half, keys, own }: { n: WordsNetwork; created: boolean; half: boolean; keys: boolean; own: boolean }) {
  const done = n.state === 'new'
  const refused = n.error !== undefined && n.code === 'changes_daily_cap' && own && ownSendable(n) ? orOwnAccount(n.error) : n.error
  const note = refused ?? (n.ready ? T.ready : created && n.state === 'absent' ? T.created : half && n.state === 'old' && !n.first ? T.earlier : undefined)
  return (
    <li class="list-row" data-testid="words-network" data-chain={n.chain} data-state={n.state ?? 'unread'}>
      <span class="list-row__main">
        <span class="list-row__title">{flatNetworkName(n.chain)}</span>
        {note && <span class="list-row__meta">{note}</span>}
        {keys && n.key && <span class="list-row__meta" data-testid="words-key">{T.key(keyShort(n.key))}</span>}
      </span>
      <span class="list-row__side">
        <span class={`state-mark state-mark--${done ? 'protected' : 'pending'}`}>
          <Glyph id={done ? 'state-yes' : 'state-part'} />
          {n.state ? T.states[n.state] : T.unread}
        </span>
      </span>
    </li>
  )
}

/** The networks, each with its words; `created`: says what the change does where the wallet isn't;
 * `half`: a change isn't finished; `keys`: each one's key too. */
const Networks = ({ of, created = false, half = false, keys = false, own = false }: { of: WordsNetwork[]; created?: boolean; half?: boolean; keys?: boolean; own?: boolean }) => (
  <ul class="list" aria-label={T.networks}>{of.map(n => <Network key={n.chain} n={n} created={created} half={half} keys={keys} own={own} />)}</ul>
)

/** What a change leaves in place beside the wallet's devices, said where someone has such a key. */
const Others = ({ of }: { of: WordsNetwork[] }) => <>{of.map(n => n.others && <OtherKeysNote key={n.chain} others={n.others} chain={n.chain} />)}</>
const guarded = (of: WordsNetwork[]) => of.some(n => n.others?.guardian)

type Act = Pick<ReturnType<typeof useAction>, 'step' | 'started' | 'busy' | 'error'>

/** Where it starts, or goes on: every network as it is now. `onGo` types words or asks the phone;
 * where signed requests wait for every network that is left, it sends them. `own`: the fold for
 * sending a network's signed change from the person's own account, where the build has a relayer:
 * one for each network whose change is signed and whose wallet is there. Where the wallet isn't
 * there yet, the change includes its creation, and only the relayer sends that. */
export function ChangeStart({ read, act, onGo, onAnew, own }: {
  read: WordsRead; act: Act; onGo: () => void; onAnew: () => void; own?: (n: WordsNetwork) => ComponentChildren
}) {
  const left = read.networks.filter(n => n.state !== 'new')
  const half = read.to !== undefined
  // before its first change the phone always knows the words in use
  const keys = read.holder === 'phone' && (half || read.networks.some(n => n.first === false))
  const second = left.length > 0 && left.every(n => n.state === 'half')
  // what was handed out for the own account can still be sent: no other new words before its time
  const handed = handedOn(read.networks)
  return (
    <Screen title={half ? T.half : T.title} back={act.busy ? undefined : '/security'} testid="change-words" data={{ half: String(half) }}>
      {half ? <p class="note note--pending" data-testid="words-left">{(second ? T.halfSecond : T.halfLead)(names(left.map(n => n.chain)))}</p> : <p>{T.lead}</p>}
      <p>{T.stays(guarded(read.networks))}</p>
      <Others of={read.networks} />
      {read.holder === 'phone' && <p>{T.phone}</p>}
      {keys && <p data-testid="words-newest">{T.newest(keyShort(read.newest))}</p>}
      <Networks of={read.networks} created half={half} keys={keys} own={!!own} />
      {own && left.filter(n => n.ready).map(n => ownSendable(n) ? own(n)
        : <p key={n.chain} class="t-small t-muted" data-testid="words-own-absent" data-chain={n.chain}>{WORDS_CHANGE_REFUSED.ownAbsent(flatNetworkName(n.chain))}</p>)}
      {half && read.holder !== 'phone' && handed && (
        <p class="t-small t-muted" data-testid="words-handed">{WORDS_CHANGE_REFUSED.handed(names(handed.chains), handed.at)}</p>
      )}
      <ErrorLine error={act.error} />
      {act.busy ? <Progress step={act.step} started={act.started} /> : (
        <ScreenFoot>
          <button type="button" class="btn btn--primary" data-testid="change-words-go" onClick={onGo}>{half ? T.goOn : T.start}</button>
          {/* the phone makes its new words with its first approval, so only here */}
          {half && read.holder !== 'phone' && !handed && <button type="button" class="btn btn--secondary" data-testid="change-words-anew" onClick={onAnew}>{T.anew}</button>}
        </ScreenFoot>
      )}
    </Screen>
  )
}

export function ChangeReview({ networks, old, steps, act, onBack, onHold }: {
  networks: WordsNetwork[]; old: boolean; steps?: StepSpec; act: Act; onBack: () => void; onHold: () => void
}) {
  return (
    <Screen title={T.review} onBack={act.busy ? undefined : onBack} steps={steps} testid="change-words-review">
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label={T.newKeys} note={T.newKeysNote}>{T.newOnly}</Fact>
          <Fact label={T.replaces} note={T.oldKeysNote}>{T.oldKeys}</Fact>
        </dl>
        <dl class="tx-facts__group">
          <Fact label={SECURITY_TEXTS.feeLabel}>{SECURITY_TEXTS.feeRelayer}</Fact>
          <Fact label={SECURITY_TEXTS.signed} note={SECURITY_TEXTS.signedNote}>{old ? T.both : T.newOnly}</Fact>
        </dl>
      </div>
      <p>{T.stays(guarded(networks))}</p>
      <Networks of={networks} created />
      <ErrorLine error={act.error} />
      {act.busy ? <Progress step={act.step} started={act.started} />
        : <ScreenFoot><HoldButton label={T.hold} testid="change-words-hold" onDone={onHold} /></ScreenFoot>}
    </Screen>
  )
}

/** Every network has the new words. `first`: the ones replaced were the wallet's first. */
export function ChangeDone({ networks, first }: { networks: WordsNetwork[]; first: boolean }) {
  const unchecked = networks.filter(n => !n.others).map(n => n.chain)
  return (
    <Screen title={T.done} back="/security" testid="change-words-done">
      <p>{T.doneLead}</p>
      <Networks of={networks} />
      <Others of={networks} />
      {unchecked.length > 0 && <p class="note note--danger" data-testid="words-unchecked">{T.unchecked(names(unchecked))}</p>}
      <p>{T.check} <a href={`#${DEVICES}`} data-testid="words-check-devices">{T.checkGo}</a></p>
      <p class="note note--pending" data-testid="words-keep">{first ? T.keepOld : T.keepFirst}</p>
      <ScreenFoot><a class="btn btn--primary" href="#/security">{T.back}</a></ScreenFoot>
    </Screen>
  )
}

/** One use of the manager's worker, which ends with it. */
async function withManager<R>(use: (manager: Core) => Promise<R>): Promise<R> {
  const manager = flatManagerSession()
  try {
    return await use(manager)
  } finally {
    manager.end()
  }
}

type At = 'start' | 'old' | 'new' | 'check' | 'review' | 'done'

/** The wallet's (browser-wallet.tsx). */
export default function ChangeWords() {
  const { env } = useWallet()
  const act = useAction()
  const [read, setRead] = useState<WordsRead | null>(null)
  const [at, setAt] = useState<At>('start')
  const [shown, setShown] = useState<{ words: string[]; questions: WordQuestion[] } | null>(null)
  const [first, setFirst] = useState(true)
  const seeds = useRef<{ old?: Uint8Array; next?: Uint8Array }>({})
  const forget = () => {
    seeds.current.old?.fill(0)
    seeds.current.next?.fill(0)
    seeds.current = {}
  }
  useEffect(() => forget, [])
  const load = async (step: (label: string) => void, anew = false) => {
    step(T.reading)
    const now = await readWords(env, await connectAll(env.db), anew)
    setRead(now)
    return now
  }
  useEffect(() => { void act.run(step => load(step)) }, [env])

  /** What is signed goes out. Each result is what the network's chain shows; the change itself is
   * forgotten with the last one, so only one that isn't finished is read again. */
  const send = async (step: (label: string) => void) => {
    const sent = await sendWords(env, await connectAll(env.db), step)
    if (sent.length && sent.every(n => n.state === 'new')) {
      setRead(r => r && { ...r, networks: sent })
      return setAt('done')
    }
    const now = await load(step)
    const failed = (chain: number) => sent.find(s => s.chain === chain && s.error !== undefined)
    setRead({ ...now, networks: now.networks.map(n => (n.state === 'new' ? { ...n, error: undefined } : n.error !== undefined ? n : { ...n, error: failed(n.chain)?.error, code: failed(n.chain)?.code })) })
    setAt('start')
  }
  /** A network's signed change from the person's own account (own-manage.tsx): handed out, and
   * settled once its chain shows the new words. Nothing is signed there. Open where the relayer
   * didn't send that network's change. */
  const ownFold = relayerConfigured() ? (n: WordsNetwork) => (
    <OwnManage key={n.chain} testid="words-own" signed network={flatNetworkName(n.chain)} open={n.error !== undefined} disabled={act.busy}
      connect={() => connectFlat(flatTestnets() ? n.chain : undefined)}
      // handed out: the screen knows at once until when it can be sent, as a later read will (lib/flat-words.ts, handedOn)
      onCall={deadline => deadline !== undefined && setRead(r => r && { ...r, networks: r.networks.map(m => (m.chain === n.chain ? { ...m, handed: String(deadline) } : m)) })}
      flow={local => ownWords(env, local)}
      onDone={() => void act.run(async step => {
        const left = (read?.networks ?? []).filter(m => m.state !== undefined && m.state !== 'new')
        const to = read?.to
        const payment = read?.payment
        // the chain is read before anything shows as done (ownDone)
        const now = await load(step)
        const networks = ownDone(now, to, payment, await unfinishedWords(env.db))
        if (!networks) return setAt('start')
        setFirst(left.every(m => m.first))
        setRead({ ...now, networks })
        setAt('done')
      })} />
  ) : undefined
  const old = !!read && needsOld(read)
  const known = read?.to !== undefined
  const steps = (now: 'old' | 'new' | 'check' | 'review'): StepSpec => {
    const all = (['old', 'new', 'check', 'review'] as const).filter(s => (s !== 'old' || old) && (s !== 'check' || !known))
    return { label: T.title, steps: all.map(s => T.steps[s]), at: all.indexOf(now) }
  }
  const go = () => {
    if (!read) return
    const left = read.networks.filter(n => n.state !== undefined && n.state !== 'new')
    setFirst(left.every(n => n.first))
    if (left.length && left.every(n => n.ready)) return void act.run(send)
    if (read.holder === 'phone') return void act.run(async step => {
      let r = read
      try {
        for (const n of left) if (!n.ready) {
          step(`Approve ${flatNetworkName(n.chain)} on your phone`)
          r = await askPhoneWords(env, r, n.chain)
        }
      } catch (e) {
        // what the phone approved before that is kept, and isn't asked for again
        if (r !== read) await load(step)
        throw e
      }
      await send(step)
    })
    act.setError(null)
    if (old) setAt('old')
    else void toNew()
  }
  /** The new words: made here, or typed again for a change that isn't finished. */
  const toNew = async () => {
    if (known) return setAt('new')
    await act.run(async step => {
      step(T.making)
      const { seed, words } = await withManager(makeWords)
      seeds.current.next = seed
      setShown({ words, questions: wordCheck(words) })
      setAt('new')
    })
  }
  const takeOld = async (text: string) => {
    const seed = await act.run(() => withManager(m => takeOldWords(m, read!, text)))
    if (!seed) return false
    seeds.current.old = seed
    await toNew()
    return true
  }
  const takeNew = async (text: string) => {
    const seed = await act.run(() => withManager(m => takeNewWords(m, read!, text)))
    if (!seed) return false
    seeds.current.next = seed
    setAt('review')
    return true
  }
  const change = () => act.run(async step => {
    const { old, next } = seeds.current
    await withManager(m => signWords(env, m, read!, { old, next: next! }, step))
    forget()
    setShown(null)
    await send(step)
  })
  const restart = () => {
    forget()
    setShown(null)
    act.setError(null)
    setAt('start')
  }

  if (!read) return (
    <Screen title={T.title} back="/security" testid="change-words">
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {act.error && <button type="button" class="btn btn--secondary" onClick={() => void act.run(step => load(step))}>{T.again}</button>}
    </Screen>
  )
  if (at === 'done') return <ChangeDone networks={read.networks} first={first} />
  if (at === 'old') {
    const absent = read.networks.filter(n => n.state === 'absent').map(n => n.chain)
    const only = read.networks.every(n => n.state !== 'old')
    return (
      <Screen title={T.oldTitle} onBack={act.busy ? undefined : restart} steps={steps('old')} testid="change-words-old">
        <p>{only ? T.oldFirst(names(absent)) : T.oldLead}</p>
        <TypedWords testid="old-words" busy={act.busy} onTake={takeOld} />
        <Progress step={act.step} started={act.started} />
        <ScreenFoot>
          <ErrorLine error={act.error} />
          <button type="submit" form="old-words" class="btn btn--primary" disabled={act.busy} data-testid="old-words-go">{T.next}</button>
        </ScreenFoot>
      </Screen>
    )
  }
  if (at === 'new' && known) return (
    <Screen title={T.newTitle} onBack={act.busy ? undefined : restart} steps={steps('new')} testid="change-words-new">
      <p>{T.newLead}</p>
      <TypedWords testid="new-words" busy={act.busy} onTake={takeNew} />
      <Progress step={act.step} started={act.started} />
      <ScreenFoot>
        <ErrorLine error={act.error} />
        <button type="submit" form="new-words" class="btn btn--primary" disabled={act.busy} data-testid="new-words-go">{T.next}</button>
      </ScreenFoot>
    </Screen>
  )
  if (at === 'new' && shown) return (
    <WordsView words={shown.words} steps={steps('new')} foot={
      <button type="button" class="btn btn--primary" data-testid="words-written" onClick={() => setAt('check')}>{WORD_TEXTS.written}</button>
    } />
  )
  if (at === 'check' && shown) return (
    <WordCheckView count={24} questions={shown.questions} onBack={() => setAt('new')} steps={() => steps('check')}
      again={<button type="button" class="btn btn--primary" data-testid="check-show-again" onClick={() => setAt('new')}>{WORD_TEXTS.again}</button>}
      next={<button type="button" class="btn btn--primary" data-testid="words-next" onClick={() => setAt('review')}>{T.next}</button>} />
  )
  if (at === 'review') return (
    <ChangeReview networks={read.networks.filter(n => n.state !== 'new')} old={old} steps={steps('review')} act={act} onBack={restart} onHold={() => void change()} />
  )
  return <ChangeStart read={read} act={act} onGo={go} onAnew={() => void act.run(step => load(step, true))} own={ownFold} />
}

/** Under the bar of every screen while a change isn't finished; opens it. */
export function WordsStrip() {
  const { env: { db } } = useWallet()
  const [left, setLeft] = useState<number[]>()
  useEffect(() => {
    const look = () => void unfinishedWords(db).then(setLeft, () => setLeft(undefined))
    look()
    return watchWords(look)
  }, [db])
  if (!left?.length || location.hash.startsWith(`#${CHANGE_WORDS}`)) return null
  return (
    <div class="submit-strip stratum--night stratum--grain" role="status" data-testid="words-strip">
      <a class="submit-strip__row" href={`#${CHANGE_WORDS}`} data-testid="words-strip-row">
        <span class="submit-strip__words">
          {T.strip}
          <span aria-hidden="true"> · </span>
          <span class="submit-strip__open">{T.open}<Chevron /></span>
        </span>
      </a>
    </div>
  )
}

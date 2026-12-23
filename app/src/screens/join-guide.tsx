// The protection guide (design/components.css, 65): text only, the wallet signs nothing here.
// One-time modal (ProtectModal, reusing OverModal from ready-over.tsx): asks whether you already
// sign for this Safe with another wallet, then shows the three example paths (Rotate a signer ·
// Recommended, Add a key, Add a key and raise the threshold; the recommended one first, Max, 22 Dec). Choosing a path closes the modal and
// opens a 2-step full-screen guide (GuideStepScreen):
//   Step 1 of 2: What changes (real numbers + before/after example)
//   Step 2 of 2: Option B 1-2 checklist (1. Copy your Winterlock signer -> 2. Make the change in
//                Safe's app, module warning if any, Open this Safe in Safe's app + See this Safe's
//                exposure + Done in sticky ScreenFoot with StepBar directly over the bottom CTA).
// Reuses migration (lib/migrate.ts), CHECK_TEXTS (check.tsx), TEXTS.modules (safe-check.tsx) and
// chainById (lib/chains.ts).

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { chainById } from '../lib/chains'
import { migration } from '../lib/migrate'
import type { SafeSigners } from '../lib/safe-check'
import { TRIES } from '../tries'
import { AddrBlocks, Chevron, Glyph, Progress, Screen, ScreenFoot, ShortAddr, StepBar, icon, useCopy } from '../ui'
import { CHECK_TEXTS } from './check'
import type { SignerKinds } from './owners'
import { OVER_TEXTS, OverModal } from './ready-over'
import { TEXTS as CHECK_SAFE } from './safe-check'

export type GuidePath = 'add' | 'raise' | 'rotate'
export type GuideStepIndex = 0 | 1
export type ModalMode = 'ask-signer' | 'choose'

/** What the guide needs about the Safe, derived from the Safe check and lib/migrate.ts. */
export interface GuideFacts {
  chain: number
  safe: Address
  threshold: number
  signers: number
  /** your Winterlock signer is already one of the Safe's signers */
  added: boolean
  /** the old signers, in the Safe's order */
  old: Address[]
  /** your signer is in and the old signers can't reach the threshold on their own */
  replaced: boolean
  /** enabled modules on the Safe */
  modules: number
  /** only watching this Safe here (not signing for it yet) */
  watching: boolean
}

export interface GuideNumbers {
  t: number
  n: number
  old: number
  hash: number
  addAfterN: number
  raiseAfterN: number
  raiseTo: number
  allMustSign: boolean
  toReplace: number
  oldLeft: number
}

/** Derives GuideFacts from a Safe check using lib/migrate.ts; null where the check found no valid
 * Safe or nothing to protect for someone who doesn't sign for it. */
export function guideFacts(result: SafeSigners, owner: Address, kinds?: SignerKinds, watching = false): GuideFacts | null {
  const m = migration(result, owner, kinds)
  if (!m) return null
  return {
    chain: result.chain,
    safe: result.safe,
    threshold: result.threshold,
    signers: result.signers.length,
    added: m.added,
    old: m.old,
    replaced: m.replaced,
    modules: result.modules,
    watching,
  }
}

/** Calculates the real threshold and signer numbers for all three example paths. */
export function guideNumbers(f: GuideFacts): GuideNumbers {
  const t = f.threshold
  const n = f.signers
  const old = f.old.length
  const hash = Math.max(0, n - old)
  const addAfterN = f.added ? n : n + 1
  const raiseAfterN = f.added ? n : n + 1
  const raiseTo = Math.max(t, old + 1)
  const toReplace = Math.max(0, old - t + 1)
  const oldLeft = old - toReplace
  return {
    t,
    n,
    old,
    hash,
    addAfterN,
    raiseAfterN,
    raiseTo,
    allMustSign: raiseTo === raiseAfterN,
    toReplace,
    oldLeft,
  }
}

/** External links for Step 2 of each path, from app/src/lib/chains.ts. */
export function guideLinks(chain: number, safe: Address): { exposure: string; safeApp: string | null } {
  const c = chainById(chain)
  const target = `${c.shortName}:${safe}`
  return {
    exposure: `https://winterlock.eth.limo/check/#/${target}`,
    safeApp: c.safeApp ? `${c.safeApp}/settings/setup?safe=${target}` : null,
  }
}

/** Parses route segments after `/guide` (`add|raise|rotate` and `1|2`). */
export function parseGuideStep(path?: string, step?: string): { path: GuidePath; step: GuideStepIndex } | null {
  if (path !== 'add' && path !== 'raise' && path !== 'rotate') return null
  if (step === '1') return { path, step: 0 }
  if (step === '2') return { path, step: 1 }
  return null
}

const plural = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`
const ofPair = (t: number, n: number) => `${t} of ${n}`

/** Every sentence of the guide modal and 2-step full-screen guide, in one place. */
export const GUIDE_TEXTS = {
  askTitle: 'Are you already a signer of this Safe?',
  askLead: 'You’re watching this Safe now.',
  askYes: 'Yes, with another wallet',
  askYesMeta: 'See how to protect this Safe with your Winterlock signer.',
  askNo: 'No, I’m not a signer',
  askNoMeta: 'Ask its signers to add your Winterlock signer, or just watch it.',
  title: 'How to protect this Safe',
  reading: 'Checking the Safe’s signers',
  failed: 'The Safe’s signers couldn’t be checked right now.',
  back: 'Back',
  next: 'Next',
  later: OVER_TEXTS.later,
  done: 'Done',
  openSafe: 'Open the Safe',
  recommended: 'Recommended',
  before: 'Before',
  after: 'After',
  now: 'Now',
  stepLabels: ['What changes', 'Make the change in Safe’s app'],
  copyStepTitle: '1. Copy your Winterlock signer',
  copyStepDoneTitle: '1. Your Winterlock signer',
  copyAddress: 'Copy address',
  copyAgain: 'Copy again',
  copied: 'Copied',
  exposureLink: 'See this Safe’s exposure',
  safeAppLink: 'Open this Safe in Safe’s app',
  paths: {
    add: 'Add a key',
    raise: 'Add a key and raise the threshold',
    rotate: 'Rotate a signer',
  } as Record<GuidePath, string>,
  /** One sentence on where this Safe stands (path chooser). */
  status: (f: GuideFacts) => {
    const g = guideNumbers(f)
    const pair = ofPair(g.t, g.n)
    if (f.added) {
      if (f.replaced) return `This Safe is ${pair}, and a signer designed to resist quantum computers must sign.`
      return `This Safe is ${pair}: your Winterlock signer is already in, but the ${g.old === 1 ? 'old signer' : `${g.old} old signers`} can still sign without it.`
    }
    if (g.n === 1) return 'This Safe is 1 of 1, and its signer isn’t designed to resist quantum computers.'
    if (g.old === g.n) return `This Safe is ${pair}, and none of its ${g.n} signers is designed to resist quantum computers.`
    return `This Safe is ${pair}, and ${g.old} old signers can still sign without one designed to resist quantum computers.`
  },
  add: {
    meta: 'Already in this Safe',
    step1: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `${CHECK_TEXTS.add.done(g.n)}${!f.replaced ? ` ${CHECK_TEXTS.add.alone(g.old)}` : ''}`
        : `${CHECK_TEXTS.add.changes(g.t, g.n)} It’s the way to try your new signer first.`,
    step2Title: (f: GuideFacts) => (f.added ? '2. Next in Safe’s app' : '2. Add it in Safe’s app'),
    step2: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? f.watching
          ? 'Your Winterlock signer is already on this Safe. Add it here to sign, then try a small payment with it. Your old wallet keeps working.'
          : `Your Winterlock signer is already on this Safe. ${CHECK_TEXTS.try.how}`
        : `${CHECK_TEXTS.add.how(g.t)} The change is made in Safe’s app, not here. Once added, come back to try a small payment with it.`,
  },
  raise: {
    step1: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `Raising the threshold from ${ofPair(g.t, g.n)} to ${ofPair(g.raiseTo, g.raiseAfterN)} puts it higher than the number of old signers (${g.old}).`
        : `This Safe goes from ${ofPair(g.t, g.n)} to ${ofPair(g.raiseTo, g.raiseAfterN)}. It helps only when the threshold is higher than the number of old signers (${g.old}).`,
    risk: (g: GuideNumbers) =>
      g.allMustSign
        ? `Risk: here every signer must sign (${ofPair(g.raiseTo, g.raiseAfterN)}). Losing one key locks the Safe.`
        : 'Risk: if every signer must sign, losing one key locks the Safe.',
    step2Title: (f: GuideFacts) => (f.added ? '2. Raise the threshold in Safe’s app' : '2. Add and raise in Safe’s app'),
    step2: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `Raise the threshold to ${ofPair(g.raiseTo, g.raiseAfterN)} in Safe’s app. ${g.t === 1 ? '1 current signer' : `${g.t} current signers`} must approve it, and the wallet signs nothing here.`
        : `Add this address as a signer and raise the threshold to ${ofPair(g.raiseTo, g.raiseAfterN)} in Safe’s app. ${g.t === 1 ? '1 current signer' : `${g.t} current signers`} must approve it, and the wallet signs nothing here.`,
  },
  rotate: {
    meta: (g: GuideNumbers) => `Stays ${g.t}/${g.n}`,
    /** after the numbers, which stay as they are */
    also: (g: GuideNumbers) => `${g.toReplace} replaced`,
    step1: (f: GuideFacts, g: GuideNumbers) => {
      if (f.replaced) return CHECK_TEXTS.replace.done(g.old)
      if (!f.added && g.n === 1) return 'Your Winterlock signer takes the old one’s place, so 1 of 1 stays 1 of 1 and no old signer is left.'
      if (!f.added)
        return `${ofPair(g.t, g.n)} stays ${ofPair(g.t, g.n)}. Replace ${plural(g.toReplace, 'old signer')} with ${g.toReplace === 1 ? 'your Winterlock signer' : 'hash-based signers'} so ${g.oldLeft === 0 ? 'no old signer is left' : `the ${plural(g.oldLeft, 'old signer')} left can’t reach ${g.t}`}.`
      if (g.old === 1) return `Your Winterlock signer is already in this Safe. Remove the old signer, or replace it with another Winterlock signer, and keep the threshold at ${g.t}.`
      return `Your Winterlock signer is already in this Safe. Replace ${plural(g.toReplace, 'old signer')} with ${g.toReplace === 1 ? 'another hash-based signer' : 'other hash-based signers'} so fewer than ${g.t} old signers are left.`
    },
    step2Title: (f: GuideFacts) => (f.replaced ? '2. Signers already updated' : '2. Replace in Safe’s app'),
    step2: {
      oneBefore: 'Replace',
      oneAfter: (t: number) => `with this address. Keep the threshold at ${t}.`,
      many: (t: number, replace: number) =>
        `${replace === 1 ? 'Replace 1 old signer with this address' : `Replace ${replace} old signers: one with this address, the ${replace === 2 ? 'other with another hash-based signer' : 'others with other hash-based signers'}`}. Keep the threshold at ${t}.`,
      addedOneBefore: 'Remove',
      addedOneAfter: (t: number) => `, or replace it with another Winterlock signer. Keep the threshold at ${t}.`,
      addedMany: (t: number) => `Remove old signers, or replace them with other Winterlock signers, until ${t === 1 ? 'none is' : `fewer than ${t} are`} left. Keep the threshold at ${t}.`,
      done: (old: number) => CHECK_TEXTS.replace.done(old),
      /** what it means, in a block of its own under the step (Max, 22 Dec), as on Check (CHECK_TEXTS.replace.locks) */
      locks: (old: number) => `After this, the old ${old === 1 ? 'signer' : 'signers'} can’t change the Safe’s signers anymore, and the Winterlock Wallet can’t yet. Add every other signer first.`,
    },
  },
  module: (m: number) => `${CHECK_SAFE.modules(m)}.`,
}

/** Your signer is in a 1 of 2 Safe beside one old one: taking the old one out leaves it 1 of 1. */
const lastOldLeaves = (f: GuideFacts, g: GuideNumbers) => f.added && g.n === 2 && g.t === 1 && g.old === 1

/** The threshold and the signers before a path and after it, as its steps leave the Safe
 * (guideNumbers); null where the path has nothing left to change. */
export function beforeAfter(path: GuidePath, f: GuideFacts, g: GuideNumbers): [[number, number], [number, number]] | null {
  const now: [number, number] = [g.t, g.n]
  if (path === 'add') return f.added ? null : [now, [g.t, g.addAfterN]]
  if (path === 'raise') return [now, [g.raiseTo, g.raiseAfterN]]
  if (f.replaced) return null
  return [now, lastOldLeaves(f, g) ? [1, 1] : now]
}

/** A path's numbers under its name (Max, 23 Dec, Q396): "3/5", the arrow, "4/6", and on Rotate how
 * many signers are replaced, as the numbers alone stay the same. A screen reader hears them in words. */
function PathNumbers(props: { path: GuidePath; facts: GuideFacts; g: GuideNumbers }) {
  const { path, facts: f, g } = props
  const is = beforeAfter(path, f, g)
  if (!is) return null
  const [[t, n], [toT, toN]] = is
  const also = path === 'rotate' && !lastOldLeaves(f, g) ? GUIDE_TEXTS.rotate.also(g) : null
  return (
    <span data-testid={`guide-numbers-${path}`}>
      <span class="sr-only">{`${ofPair(t, n)} to ${ofPair(toT, toN)}${also ? `, ${also}` : ''}`}</span>
      <span class="guide-numbers__pair" aria-hidden="true">
        {t}/{n}
        <svg focusable="false">
          <use href={icon('nav-arrow')} />
        </svg>
        {toT}/{toN}
        {also && <span class="guide-numbers__also">{also}</span>}
      </span>
    </span>
  )
}

/** A card's threshold and signers, "3/5", "3 of 5" for a screen reader. */
const Pair = (props: { value: [number, number] }) => (
  <>
    <span aria-hidden="true">{props.value.join('/')}</span>
    <span class="sr-only">{ofPair(...props.value)}</span>
  </>
)

interface Side {
  label?: string
  value: [number, number]
  meta: string
}

/** One small before/after example card pair, using the Safe's real numbers. */
function BeforeAfter(props: { before: Side; after: Side; pending?: boolean }) {
  return (
    <div class="guide-example" data-testid="guide-example">
      <div class="guide-example__card" data-testid="guide-example-before">
        <span class="guide-example__label">{props.before.label ?? GUIDE_TEXTS.before}</span>
        <span class="guide-example__value">
          <Pair value={props.before.value} />
        </span>
        <span class="guide-example__meta">{props.before.meta}</span>
      </div>
      <svg class="guide-example__arrow" aria-hidden="true" focusable="false">
        <use href={icon('nav-arrow')} />
      </svg>
      <div class={`guide-example__card ${props.pending ? 'guide-example__card--pending' : 'guide-example__card--after'}`} data-testid="guide-example-after">
        <span class="guide-example__label">{props.after.label ?? GUIDE_TEXTS.after}</span>
        <span class="guide-example__value">
          <Pair value={props.after.value} />
        </span>
        <span class="guide-example__meta">{props.after.meta}</span>
      </div>
    </div>
  )
}

function signerSummary(old: number, hash: number, yours: boolean) {
  const parts: string[] = []
  if (hash > 0) parts.push(hash === 1 && yours ? '1 yours' : `${hash} hash-based`)
  if (old > 0) parts.push(`${old} old`)
  return parts.join(', ') || '0 signers'
}

function StepExample(props: { path: GuidePath; facts: GuideFacts; g: GuideNumbers }) {
  const { path, facts: f, g } = props
  if (path === 'add') {
    if (f.added) {
      return g.n === 1 ? (
        <BeforeAfter
          before={{ label: GUIDE_TEXTS.before, value: [1, 1], meta: '1 old' }}
          after={{ label: GUIDE_TEXTS.now, value: [1, 1], meta: '1 yours' }}
          pending={!f.replaced}
        />
      ) : (
        <BeforeAfter
          before={{ label: GUIDE_TEXTS.before, value: [g.t, g.n - 1], meta: signerSummary(g.old, Math.max(0, g.hash - 1), false) }}
          after={{ label: GUIDE_TEXTS.now, value: [g.t, g.n], meta: signerSummary(g.old, g.hash, g.hash === 1) }}
          pending={!f.replaced}
        />
      )
    }
    return (
      <BeforeAfter
        before={{ value: [g.t, g.n], meta: signerSummary(g.old, g.hash, false) }}
        after={{ value: [g.t, g.addAfterN], meta: signerSummary(g.old, g.hash + 1, g.hash === 0) }}
        pending
      />
    )
  }
  if (path === 'raise') {
    const afterHash = g.raiseAfterN - g.old
    return (
      <BeforeAfter
        before={{ value: [g.t, g.n], meta: signerSummary(g.old, g.hash, f.added) }}
        after={{ value: [g.raiseTo, g.raiseAfterN], meta: signerSummary(g.old, afterHash, afterHash === 1) }}
      />
    )
  }
  if (lastOldLeaves(f, g)) {
    return (
      <BeforeAfter
        before={{ value: [1, 2], meta: '1 yours, 1 old' }}
        after={{ value: [1, 1], meta: '1 yours' }}
      />
    )
  }
  const afterHash = g.n - g.oldLeft
  return (
    <BeforeAfter
      before={{ value: [g.t, g.n], meta: signerSummary(g.old, g.hash, f.added) }}
      after={{ value: [g.t, g.n], meta: signerSummary(g.oldLeft, afterHash, afterHash === 1) }}
    />
  )
}

function ModuleNote(props: { modules: number }) {
  if (props.modules <= 0) return null
  return (
    <div class="note note--pending" data-testid="guide-module">
      <p>{GUIDE_TEXTS.module(props.modules)}</p>
    </div>
  )
}

function ExternalLink(props: { href: string; label: string; testid: string; primary?: boolean }) {
  return (
    <a class={`btn ${props.primary ? 'btn--primary' : 'btn--secondary'}`} href={props.href} target="_blank" rel="noopener noreferrer" data-testid={props.testid}>
      {props.label}
      <svg class="menu__external" aria-hidden="true" focusable="false">
        <use href={icon('nav-external')} />
      </svg>
    </a>
  )
}

/** One-time modal over `under`: asks whether the member already signs for this Safe with another
 * wallet (`ask-signer`), then lets them choose one of the three protection paths (`choose`).
 * Choosing a path closes the modal and opens the path full-screen (`onChoosePath`). */
export function ProtectModal(props: {
  open: boolean
  onClose: () => void
  onChoosePath: (path: GuidePath) => void
  onAskToBeAdded?: () => void
  facts: GuideFacts | null
  loading?: boolean
  initialMode?: ModalMode
  under: ComponentChildren
}) {
  const { open, onClose, onChoosePath, onAskToBeAdded, facts, loading, under } = props
  const defaultMode: ModalMode = props.initialMode ?? (facts?.added ? 'choose' : 'ask-signer')
  const [mode, setMode] = useState<ModalMode>(defaultMode)
  // If facts finish loading and the member's Winterlock signer is already in, skip the signer question.
  const activeMode: ModalMode = facts?.added ? 'choose' : mode
  const titleId = 'guide-over-title'
  const g = facts ? guideNumbers(facts) : null
  const T = GUIDE_TEXTS
  const ask = TRIES.watched ?? { title: T.askTitle, lead: T.askLead, yes: T.askYes, yesMeta: T.askYesMeta, no: T.askNo, noMeta: T.askNoMeta, later: T.later }

  return (
    <OverModal
      open={open}
      canClose
      onClose={onClose}
      labelledBy={titleId}
      focusKey={loading ? 'loading' : activeMode}
      testid="guide-over"
      data={{ view: activeMode }}
      panelClass="guide-over__panel"
      under={under}
    >
      {loading ? (
        <>
          <div class="guide-over__head">
            <h2 class="ready-over__title" id={titleId}>
              {GUIDE_TEXTS.title}
            </h2>
          </div>
          <Progress step={{ label: GUIDE_TEXTS.reading }} />
          <div class="guide-over__foot">
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </div>
        </>
      ) : !facts || !g ? (
        <>
          <div class="guide-over__head">
            <h2 class="ready-over__title" id={titleId}>
              {GUIDE_TEXTS.title}
            </h2>
          </div>
          <div class="guide-over__body">
            <p data-testid="guide-failed">{GUIDE_TEXTS.failed}</p>
          </div>
          <div class="guide-over__foot">
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </div>
        </>
      ) : activeMode === 'ask-signer' ? (
        <>
          <div class="guide-over__head">
            <h2 class="ready-over__title" id={titleId}>
              {ask.title}
            </h2>
            <p class="ready-over__line" data-testid="guide-ask-lead">
              {ask.lead}
            </p>
          </div>
          <ul class="list guide-over__choices" data-testid="guide-signer-choices">
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-signer-yes" onClick={() => setMode('choose')}>
                <span class="list-row__main">
                  <span class="list-row__title">{ask.yes}</span>
                  <span class="list-row__meta">{ask.yesMeta}</span>
                </span>
                <Chevron />
              </button>
            </li>
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-signer-no" onClick={() => (onAskToBeAdded ? onAskToBeAdded() : onClose())}>
                <span class="list-row__main">
                  <span class="list-row__title">{ask.no}</span>
                  <span class="list-row__meta">{ask.noMeta}</span>
                </span>
                <Chevron />
              </button>
            </li>
          </ul>
          <div class="guide-over__foot">
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {ask.later}
            </button>
          </div>
        </>
      ) : (
        <>
          <div class="guide-over__head">
            <h2 class="ready-over__title" id={titleId}>
              {GUIDE_TEXTS.title}
            </h2>
            <p class="ready-over__line" data-testid="guide-status">
              {GUIDE_TEXTS.status(facts)}
            </p>
          </div>
          <ModuleNote modules={facts.modules} />
          <ul class="list guide-over__choices" data-testid="guide-choices">
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-path-rotate" onClick={() => onChoosePath('rotate')}>
                <span class="list-row__main">
                  <span class="guide-over__choice-head">
                    <span class="list-row__title">{GUIDE_TEXTS.paths.rotate}</span>
                    <span class="guide-over__tag" data-testid="guide-recommended">
                      {GUIDE_TEXTS.recommended}
                    </span>
                  </span>
                  <span class="list-row__meta">{beforeAfter('rotate', facts, g) ? <PathNumbers path="rotate" facts={facts} g={g} /> : GUIDE_TEXTS.rotate.meta(g)}</span>
                </span>
                <Chevron />
              </button>
            </li>
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-path-add" onClick={() => onChoosePath('add')}>
                <span class="list-row__main">
                  <span class="guide-over__choice-head">
                    <span class="list-row__title">{GUIDE_TEXTS.paths.add}</span>
                    {facts.added && (
                      <span class="state-mark state-mark--protected" data-testid="guide-add-done">
                        <Glyph id="state-yes" />
                        {GUIDE_TEXTS.done}
                      </span>
                    )}
                  </span>
                  <span class="list-row__meta">{beforeAfter('add', facts, g) ? <PathNumbers path="add" facts={facts} g={g} /> : GUIDE_TEXTS.add.meta}</span>
                </span>
                <Chevron />
              </button>
            </li>
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-path-raise" onClick={() => onChoosePath('raise')}>
                <span class="list-row__main">
                  <span class="list-row__title">{GUIDE_TEXTS.paths.raise}</span>
                  <span class="list-row__meta"><PathNumbers path="raise" facts={facts} g={g} /></span>
                </span>
                <Chevron />
              </button>
            </li>
          </ul>
          <div class="guide-over__foot">
            {!facts.added && props.initialMode !== 'choose' && (
              <button type="button" class="btn btn--secondary" data-testid="guide-back" onClick={() => setMode('ask-signer')}>
                {GUIDE_TEXTS.back}
              </button>
            )}
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </div>
        </>
      )}
    </OverModal>
  )
}

/** Full-screen 2-step path guide (`add`, `raise`, `rotate`; step 0 or 1):
 * - Step 1 of 2: what changes (real numbers + Before/After card + path explanation)
 * - Step 2 of 2: Option B 1-2 checklist (1. Copy your Winterlock signer -> 2. Make the change in
 *   Safe's app, module warning if enabled, sticky ScreenFoot with StepBar over Open this Safe in
 *   Safe's app, See this Safe's exposure, and Done). Escape closes cleanly on every view. */
export function GuideStepScreen(props: {
  path: GuidePath
  step: GuideStepIndex
  facts: GuideFacts | null
  owner: Address
  loading?: boolean
  backRoute: string
  nextRoute?: string
  onClose: () => void
  onOpenSafe: () => void
}) {
  const { path, step, facts, owner, loading, backRoute, nextRoute, onClose, onOpenSafe } = props
  const [copiedNow, copy] = useCopy(owner)
  const [everCopied, setEverCopied] = useState(false)
  const copied = everCopied || copiedNow
  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return
      e.preventDefault()
      onClose()
    }
    addEventListener('keydown', onKey)
    return () => removeEventListener('keydown', onKey)
  }, [onClose])

  const g = facts ? guideNumbers(facts) : null
  const links = facts ? guideLinks(facts.chain, facts.safe) : null
  const step1Done = copied || !!facts?.added

  return (
    <Screen title={GUIDE_TEXTS.paths[path]} back={backRoute} testid="guide-screen" data={{ path, step: String(step + 1) }}>
      {loading ? (
        <Progress step={{ label: GUIDE_TEXTS.reading }} />
      ) : !facts || !g || !links ? (
        <p data-testid="guide-failed">{GUIDE_TEXTS.failed}</p>
      ) : (
        <div class="guide-step" data-testid="guide-step-body">
          {step === 0 && (
            <>
              <StepExample path={path} facts={facts} g={g} />
              {path === 'add' && (
                <>
                  {facts.added && (
                    <span class="state-mark state-mark--protected" data-testid="guide-add-done">
                      <Glyph id="state-yes" />
                      {GUIDE_TEXTS.done}
                    </span>
                  )}
                  <p data-testid="guide-copy-text">{GUIDE_TEXTS.add.step1(facts, g)}</p>
                </>
              )}
              {path === 'raise' && (
                <>
                  <p data-testid="guide-copy-text">{GUIDE_TEXTS.raise.step1(facts, g)}</p>
                  <div class="note note--pending" data-testid="guide-risk">
                    <p>{GUIDE_TEXTS.raise.risk(g)}</p>
                  </div>
                </>
              )}
              {path === 'rotate' && <p data-testid="guide-copy-text">{GUIDE_TEXTS.rotate.step1(facts, g)}</p>}
            </>
          )}
          {step === 1 && (
            <>
              <ol class="guide-checklist" data-testid="guide-checklist">
                <li class={`guide-check-card${!step1Done ? ' guide-check-card--active' : ''}`} data-testid="guide-check-1">
                  <div class="guide-check-card__head">
                    <span class="guide-check-card__title">
                      {facts.added && path === 'add' ? GUIDE_TEXTS.copyStepDoneTitle : GUIDE_TEXTS.copyStepTitle}
                    </span>
                    {copied ? (
                      <span class="state-mark state-mark--protected" data-testid="guide-copied">
                        <Glyph id="state-yes" />
                        {GUIDE_TEXTS.copied}
                      </span>
                    ) : facts.added && path === 'add' ? (
                      <span class="state-mark state-mark--protected" data-testid="guide-add-done">
                        <Glyph id="state-yes" />
                        {GUIDE_TEXTS.done}
                      </span>
                    ) : null}
                  </div>
                  <AddrBlocks value={owner} testid="guide-your-address" />
                  <button
                    type="button"
                    class="btn btn--secondary"
                    data-testid="guide-copy"
                    onClick={() => {
                      copy()
                      setEverCopied(true)
                    }}
                  >
                    {copied ? GUIDE_TEXTS.copyAgain : GUIDE_TEXTS.copyAddress}
                  </button>
                </li>
                <li class={`guide-check-card${step1Done ? ' guide-check-card--active' : ''}`} data-testid="guide-check-2">
                  <span class="guide-check-card__title">
                    {path === 'add'
                      ? GUIDE_TEXTS.add.step2Title(facts)
                      : path === 'raise'
                        ? GUIDE_TEXTS.raise.step2Title(facts)
                        : GUIDE_TEXTS.rotate.step2Title(facts)}
                  </span>
                  <p data-testid="guide-copy-text">
                    {path === 'add' ? (
                      GUIDE_TEXTS.add.step2(facts, g)
                    ) : path === 'raise' ? (
                      GUIDE_TEXTS.raise.step2(facts, g)
                    ) : facts.replaced ? (
                      GUIDE_TEXTS.rotate.step2.done(g.old)
                    ) : !facts.added && g.old === 1 ? (
                      <>
                        {GUIDE_TEXTS.rotate.step2.oneBefore} <ShortAddr value={facts.old[0]} /> {GUIDE_TEXTS.rotate.step2.oneAfter(g.t)}
                      </>
                    ) : !facts.added ? (
                      GUIDE_TEXTS.rotate.step2.many(g.t, g.toReplace)
                    ) : g.old === 1 ? (
                      <>
                        {GUIDE_TEXTS.rotate.step2.addedOneBefore} <ShortAddr value={facts.old[0]} />
                        {GUIDE_TEXTS.rotate.step2.addedOneAfter(g.t)}
                      </>
                    ) : (
                      GUIDE_TEXTS.rotate.step2.addedMany(g.t)
                    )}
                  </p>
                  {path === 'rotate' && !facts.replaced && (
                    <div class="note note--pending" data-testid="guide-locks">
                      <p>{GUIDE_TEXTS.rotate.step2.locks(g.old)}</p>
                    </div>
                  )}
                </li>
              </ol>
              <ModuleNote modules={facts.modules} />
            </>
          )}
        </div>
      )}
      <ScreenFoot testid="guide-foot">
        <StepBar label={GUIDE_TEXTS.paths[path]} steps={GUIDE_TEXTS.stepLabels} at={step} />
        {step === 0 && nextRoute ? (
          <>
            <a class="btn btn--primary" href={`#${nextRoute}`} data-testid="guide-next">
              {GUIDE_TEXTS.next}
            </a>
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </>
        ) : links ? (
          <div class="guide-foot-stack" data-testid="guide-links">
            {links.safeApp ? (
              <>
                <ExternalLink href={links.safeApp} label={GUIDE_TEXTS.safeAppLink} testid="guide-link-safe-app" primary />
                <div class="guide-foot-row">
                  <ExternalLink href={links.exposure} label={GUIDE_TEXTS.exposureLink} testid="guide-link-exposure" />
                  <button type="button" class="btn btn--quiet" data-testid="guide-open" onClick={onOpenSafe}>
                    {GUIDE_TEXTS.done}
                  </button>
                </div>
              </>
            ) : (
              <>
                <ExternalLink href={links.exposure} label={GUIDE_TEXTS.exposureLink} testid="guide-link-exposure" />
                <div class="guide-foot-row">
                  <button type="button" class="btn btn--primary" data-testid="guide-open" onClick={onOpenSafe}>
                    {GUIDE_TEXTS.openSafe}
                  </button>
                  <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
                    {GUIDE_TEXTS.later}
                  </button>
                </div>
              </>
            )}
          </div>
        ) : (
          <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
            {GUIDE_TEXTS.later}
          </button>
        )}
      </ScreenFoot>
    </Screen>
  )
}

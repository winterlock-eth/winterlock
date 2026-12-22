// The protection guide modal over a grey background (design/components.css, 65): text only, the
// wallet signs nothing here. One idea per view: first where this Safe stands and three example
// paths (Add a key, Add a key and raise the threshold, Rotate a signer), then each path's three
// steps with the Safe's real numbers, a small before/after example, the user's Winterlock signer
// address with Copy, a module warning where one is enabled, and external links on the last view.
// Reuses OverModal (ready-over.tsx), migration (lib/migrate.ts), CHECK_TEXTS (check.tsx) and
// TEXTS.modules (safe-check.tsx).

import type { ComponentChildren } from 'preact'
import { useState } from 'preact/hooks'
import type { Address } from 'viem'
import { chainById } from '../lib/chains'
import { migration } from '../lib/migrate'
import type { SafeSigners } from '../lib/safe-check'
import { AddrBlocks, Chevron, CopyButton, Glyph, Progress, ShortAddr, icon } from '../ui'
import { CHECK_TEXTS } from './check'
import type { SignerKinds } from './owners'
import { OVER_TEXTS, OverModal } from './ready-over'
import { TEXTS as CHECK_SAFE } from './safe-check'

export type GuidePath = 'add' | 'raise' | 'rotate'
export type GuideStepIndex = 0 | 1 | 2
export type GuideView = { kind: 'choose' } | { kind: 'step'; path: GuidePath; step: GuideStepIndex }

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
  /** signer count after adding your Winterlock signer (unchanged if already in) */
  addAfterN: number
  /** signer count in the raise path (n + 1 unless already in) */
  raiseAfterN: number
  /** threshold needed so the old signers can't reach it on their own */
  raiseTo: number
  /** every signer must sign after raising */
  allMustSign: boolean
  /** how many old signers must be replaced so those left can't reach t */
  toReplace: number
  /** old signers left after rotating toReplace of them */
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

/** External links for the last view of each path, from app/src/lib/chains.ts. */
export function guideLinks(chain: number, safe: Address): { exposure: string; safeApp: string | null } {
  const c = chainById(chain)
  const target = `${c.shortName}:${safe}`
  return {
    exposure: `https://winterlock.eth.limo/check/#/${target}`,
    safeApp: c.safeApp ? `${c.safeApp}/settings/setup?safe=${target}` : null,
  }
}

/** Parses route segments after `/guide` (`add|raise|rotate` and `1|2|3`) into an initial view. */
export function parseGuideView(path?: string, step?: string): GuideView {
  if (path !== 'add' && path !== 'raise' && path !== 'rotate') return { kind: 'choose' }
  const n = Number(step)
  const idx: GuideStepIndex = n === 2 ? 1 : n === 3 ? 2 : 0
  return { kind: 'step', path, step: idx }
}

const plural = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`
const ofPair = (t: number, n: number) => `${t} of ${n}`

/** Every sentence of the guide modal, in one place. */
export const GUIDE_TEXTS = {
  title: 'How to protect this Safe',
  reading: 'Checking the Safe’s signers',
  failed: 'The Safe’s signers couldn’t be checked right now.',
  back: 'Back',
  next: 'Next',
  later: OVER_TEXTS.later,
  done: 'Done',
  recommended: 'Recommended',
  before: 'Before',
  after: 'After',
  now: 'Now',
  stepOf: (step: number, total: number) => `Step ${step} of ${total}`,
  stepLabels: ['What changes', 'Your Winterlock signer', 'Next in Safe’s app'],
  yourSignerTitle: 'Your Winterlock signer',
  nextInAppTitle: 'Next in Safe’s app',
  exposureLink: 'See this Safe’s exposure',
  safeAppLink: 'Open this Safe in Safe’s app',
  paths: {
    add: 'Add a key',
    raise: 'Add a key and raise the threshold',
    rotate: 'Rotate a signer',
  } as Record<GuidePath, string>,
  /** One sentence on where this Safe stands (first view). */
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
    meta: (f: GuideFacts, g: GuideNumbers) => (f.added ? 'Already in this Safe' : `${ofPair(g.t, g.n)} to ${ofPair(g.t, g.addAfterN)}`),
    step1: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `${CHECK_TEXTS.add.done(g.n)}${!f.replaced ? ` ${CHECK_TEXTS.add.alone(g.old)}` : ''}`
        : `${CHECK_TEXTS.add.changes(g.t, g.n)} It’s the way to try your new signer first.`,
    step2: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? 'Your Winterlock signer is already on this Safe. You can check its address against Safe’s app below.'
        : `${CHECK_TEXTS.add.how(g.t)} The change is made in Safe’s app, not here.`,
    step3: (f: GuideFacts) =>
      f.added
        ? f.watching
          ? 'Add this Safe here to sign for it, then try a small payment with your Winterlock signer. Your old wallet keeps working.'
          : CHECK_TEXTS.try.how
        : 'Once your signer is added in Safe’s app, come back here to try a small payment with it. Your old wallet keeps working.',
  },
  raise: {
    meta: (g: GuideNumbers) => `${ofPair(g.t, g.n)} to ${ofPair(g.raiseTo, g.raiseAfterN)}`,
    step1: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `Raising the threshold from ${ofPair(g.t, g.n)} to ${ofPair(g.raiseTo, g.raiseAfterN)} puts it higher than the number of old signers (${g.old}).`
        : `This Safe goes from ${ofPair(g.t, g.n)} to ${ofPair(g.raiseTo, g.raiseAfterN)}. It helps only when the threshold is higher than the number of old signers (${g.old}).`,
    risk: (g: GuideNumbers) =>
      g.allMustSign
        ? `Risk: here every signer must sign (${ofPair(g.raiseTo, g.raiseAfterN)}). Losing one key locks the Safe.`
        : 'Risk: if every signer must sign, losing one key locks the Safe.',
    step2: (f: GuideFacts, g: GuideNumbers) =>
      f.added
        ? `Your Winterlock signer is already on this Safe. In Safe’s app, raise the threshold to ${ofPair(g.raiseTo, g.raiseAfterN)}.`
        : `In Safe’s app, add this address as a signer and raise the threshold to ${ofPair(g.raiseTo, g.raiseAfterN)}.`,
    step3: (g: GuideNumbers) =>
      `The change is made in Safe’s app. ${g.t === 1 ? '1 current signer' : `${g.t} current signers`} must approve it, and the wallet signs nothing here.`,
  },
  rotate: {
    meta: (f: GuideFacts, g: GuideNumbers) =>
      f.added && g.n === 2 && g.t === 1 && g.old === 1 ? '1 of 2 to 1 of 1' : `${ofPair(g.t, g.n)} stays ${ofPair(g.t, g.n)}`,
    step1: (f: GuideFacts, g: GuideNumbers) => {
      if (f.replaced) return CHECK_TEXTS.replace.done(g.old)
      if (!f.added && g.n === 1) return 'Your Winterlock signer takes the old one’s place, so 1 of 1 stays 1 of 1 and no old signer is left.'
      if (!f.added)
        return `${ofPair(g.t, g.n)} stays ${ofPair(g.t, g.n)}. Replace ${plural(g.toReplace, 'old signer')} with ${g.toReplace === 1 ? 'your Winterlock signer' : 'hash-based signers'} so ${g.oldLeft === 0 ? 'no old signer is left' : `the ${plural(g.oldLeft, 'old signer')} left can’t reach ${g.t}`}.`
      if (g.old === 1) return `Your Winterlock signer is already in this Safe. Remove the old signer, or replace it with another Winterlock signer, and keep the threshold at ${g.t}.`
      return `Your Winterlock signer is already in this Safe. Replace ${plural(g.toReplace, 'old signer')} with ${g.toReplace === 1 ? 'another hash-based signer' : 'other hash-based signers'} so fewer than ${g.t} old signers are left.`
    },
    step2: {
      oneBefore: 'In Safe’s app, replace',
      oneAfter: (t: number) => `with this address and keep the threshold at ${t}.`,
      many: (t: number) => `In Safe’s app, replace an old signer with this address and keep the threshold at ${t}.`,
      addedOneBefore: 'Your Winterlock signer is already in this Safe. In Safe’s app, remove',
      addedOneAfter: (t: number) => `, or replace it with another Winterlock signer, and keep the threshold at ${t}.`,
      addedMany: (t: number) => `Your Winterlock signer is already in this Safe. ${CHECK_TEXTS.replace.many(t)} ${CHECK_TEXTS.replace.where(t)}`,
      done: 'Your Winterlock signer is already in this Safe.',
    },
    step3: (f: GuideFacts, g: GuideNumbers) => (f.replaced ? CHECK_TEXTS.replace.done(g.old) : CHECK_TEXTS.replace.locks(g.old)),
  },
  module: (m: number) => `${CHECK_SAFE.modules(m)}.`,
}

/** One small before/after example card pair, using the Safe's real numbers. */
function BeforeAfter(props: { before: { label?: string; value: string; meta: string }; after: { label?: string; value: string; meta: string }; pending?: boolean }) {
  return (
    <div class="guide-example" data-testid="guide-example">
      <div class="guide-example__card" data-testid="guide-example-before">
        <span class="guide-example__label">{props.before.label ?? GUIDE_TEXTS.before}</span>
        <span class="guide-example__value">{props.before.value}</span>
        <span class="guide-example__meta">{props.before.meta}</span>
      </div>
      <svg class="guide-example__arrow" aria-hidden="true" focusable="false">
        <use href={icon('nav-arrow')} />
      </svg>
      <div class={`guide-example__card ${props.pending ? 'guide-example__card--pending' : 'guide-example__card--after'}`} data-testid="guide-example-after">
        <span class="guide-example__label">{props.after.label ?? GUIDE_TEXTS.after}</span>
        <span class="guide-example__value">{props.after.value}</span>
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
          before={{ label: GUIDE_TEXTS.before, value: '1 of 1', meta: '1 old' }}
          after={{ label: GUIDE_TEXTS.now, value: '1 of 1', meta: '1 yours' }}
          pending={!f.replaced}
        />
      ) : (
        <BeforeAfter
          before={{ label: GUIDE_TEXTS.before, value: ofPair(g.t, g.n - 1), meta: signerSummary(g.old, Math.max(0, g.hash - 1), false) }}
          after={{ label: GUIDE_TEXTS.now, value: ofPair(g.t, g.n), meta: signerSummary(g.old, g.hash, g.hash === 1) }}
          pending={!f.replaced}
        />
      )
    }
    return (
      <BeforeAfter
        before={{ value: ofPair(g.t, g.n), meta: signerSummary(g.old, g.hash, false) }}
        after={{ value: ofPair(g.t, g.addAfterN), meta: signerSummary(g.old, g.hash + 1, g.hash === 0) }}
        pending
      />
    )
  }
  if (path === 'raise') {
    const afterHash = g.raiseAfterN - g.old
    return (
      <BeforeAfter
        before={{ value: ofPair(g.t, g.n), meta: signerSummary(g.old, g.hash, f.added) }}
        after={{ value: ofPair(g.raiseTo, g.raiseAfterN), meta: signerSummary(g.old, afterHash, afterHash === 1) }}
      />
    )
  }
  // rotate
  if (f.added && g.n === 2 && g.t === 1 && g.old === 1) {
    return (
      <BeforeAfter
        before={{ value: '1 of 2', meta: '1 yours, 1 old' }}
        after={{ value: '1 of 1', meta: '1 yours' }}
      />
    )
  }
  const afterHash = g.n - g.oldLeft
  return (
    <BeforeAfter
      before={{ value: ofPair(g.t, g.n), meta: signerSummary(g.old, g.hash, f.added) }}
      after={{ value: ofPair(g.t, g.n), meta: signerSummary(g.oldLeft, afterHash, afterHash === 1) }}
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

function StepBands(props: { step: GuideStepIndex }) {
  return (
    <div class="guide-over__step" data-testid="guide-step-count">
      <ol class="step-bar__bands" aria-hidden="true">
        {GUIDE_TEXTS.stepLabels.map((_, i) => (
          <li key={i} class="step-bar__band" data-state={i < props.step ? 'done' : i === props.step ? 'now' : 'next'} />
        ))}
      </ol>
      <span>{GUIDE_TEXTS.stepOf(props.step + 1, 3)}</span>
    </div>
  )
}

function ExternalLink(props: { href: string; label: string; primary?: boolean; testid: string }) {
  return (
    <a class={`btn ${props.primary ? 'btn--primary' : 'btn--secondary'}`} href={props.href} target="_blank" rel="noopener noreferrer" data-testid={props.testid}>
      {props.label}
      <svg class="menu__external" aria-hidden="true" focusable="false">
        <use href={icon('nav-external')} />
      </svg>
    </a>
  )
}

/** The guide modal over `under`. `facts`: null while loading or on failure (`loading` / `failed`). */
export function ProtectGuide(props: {
  open: boolean
  onClose: () => void
  facts: GuideFacts | null
  owner: Address
  loading?: boolean
  initialView?: GuideView
  under: ComponentChildren
}) {
  const { open, onClose, facts, owner, loading, under } = props
  const [view, setView] = useState<GuideView>(() => props.initialView ?? { kind: 'choose' })
  const titleId = 'guide-over-title'
  const focusKey = view.kind === 'choose' ? (loading ? 'loading' : 'choose') : `${view.path}-${view.step}`

  const g = facts ? guideNumbers(facts) : null
  const links = facts ? guideLinks(facts.chain, facts.safe) : null

  function back() {
    if (view.kind !== 'step') return
    if (view.step === 0) setView({ kind: 'choose' })
    else setView({ kind: 'step', path: view.path, step: (view.step - 1) as GuideStepIndex })
  }

  function next() {
    if (view.kind !== 'step' || view.step >= 2) return
    setView({ kind: 'step', path: view.path, step: (view.step + 1) as GuideStepIndex })
  }

  const data: Record<string, string | undefined> =
    view.kind === 'choose'
      ? { view: 'choose' }
      : { view: 'step', path: view.path, step: String(view.step + 1) }

  return (
    <OverModal open={open} canClose onClose={onClose} labelledBy={titleId} focusKey={focusKey} testid="guide-over" data={data} panelClass="guide-over__panel" under={under}>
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
      ) : !facts || !g || !links ? (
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
      ) : view.kind === 'choose' ? (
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
              <button type="button" class="list-row list-row--link" data-testid="guide-path-add" onClick={() => setView({ kind: 'step', path: 'add', step: 0 })}>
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
                  <span class="list-row__meta">{GUIDE_TEXTS.add.meta(facts, g)}</span>
                </span>
                <Chevron />
              </button>
            </li>
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-path-raise" onClick={() => setView({ kind: 'step', path: 'raise', step: 0 })}>
                <span class="list-row__main">
                  <span class="list-row__title">{GUIDE_TEXTS.paths.raise}</span>
                  <span class="list-row__meta">{GUIDE_TEXTS.raise.meta(g)}</span>
                </span>
                <Chevron />
              </button>
            </li>
            <li>
              <button type="button" class="list-row list-row--link" data-testid="guide-path-rotate" onClick={() => setView({ kind: 'step', path: 'rotate', step: 0 })}>
                <span class="list-row__main">
                  <span class="guide-over__choice-head">
                    <span class="list-row__title">{GUIDE_TEXTS.paths.rotate}</span>
                    <span class="guide-over__tag" data-testid="guide-recommended">
                      {GUIDE_TEXTS.recommended}
                    </span>
                  </span>
                  <span class="list-row__meta">{GUIDE_TEXTS.rotate.meta(facts, g)}</span>
                </span>
                <Chevron />
              </button>
            </li>
          </ul>
          <div class="guide-over__foot">
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </div>
        </>
      ) : (
        <>
          <div class="guide-over__head">
            <StepBands step={view.step} />
            <h2 class="ready-over__title" id={titleId}>
              {view.step === 0 ? GUIDE_TEXTS.paths[view.path] : view.step === 1 ? GUIDE_TEXTS.yourSignerTitle : GUIDE_TEXTS.nextInAppTitle}
            </h2>
          </div>
          <div class="guide-over__body" data-testid="guide-step-body">
            {view.step === 0 && (
              <>
                <StepExample path={view.path} facts={facts} g={g} />
                {view.path === 'add' && (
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
                {view.path === 'raise' && (
                  <>
                    <p data-testid="guide-copy-text">{GUIDE_TEXTS.raise.step1(facts, g)}</p>
                    <div class="note note--pending" data-testid="guide-risk">
                      <p>{GUIDE_TEXTS.raise.risk(g)}</p>
                    </div>
                  </>
                )}
                {view.path === 'rotate' && <p data-testid="guide-copy-text">{GUIDE_TEXTS.rotate.step1(facts, g)}</p>}
              </>
            )}
            {view.step === 1 && (
              <>
                <p data-testid="guide-copy-text">
                  {view.path === 'add' ? (
                    GUIDE_TEXTS.add.step2(facts, g)
                  ) : view.path === 'raise' ? (
                    GUIDE_TEXTS.raise.step2(facts, g)
                  ) : facts.replaced ? (
                    GUIDE_TEXTS.rotate.step2.done
                  ) : !facts.added && g.old === 1 ? (
                    <>
                      {GUIDE_TEXTS.rotate.step2.oneBefore} <ShortAddr value={facts.old[0]} /> {GUIDE_TEXTS.rotate.step2.oneAfter(g.t)}
                    </>
                  ) : !facts.added ? (
                    GUIDE_TEXTS.rotate.step2.many(g.t)
                  ) : g.old === 1 ? (
                    <>
                      {GUIDE_TEXTS.rotate.step2.addedOneBefore} <ShortAddr value={facts.old[0]} />
                      {GUIDE_TEXTS.rotate.step2.addedOneAfter(g.t)}
                    </>
                  ) : (
                    GUIDE_TEXTS.rotate.step2.addedMany(g.t)
                  )}
                </p>
                <AddrBlocks value={owner} testid="guide-your-address" />
                <CopyButton text={owner} testid="guide-copy" />
              </>
            )}
            {view.step === 2 && (
              <>
                <p data-testid="guide-copy-text">
                  {view.path === 'add' ? GUIDE_TEXTS.add.step3(facts) : view.path === 'raise' ? GUIDE_TEXTS.raise.step3(g) : GUIDE_TEXTS.rotate.step3(facts, g)}
                </p>
                <ModuleNote modules={facts.modules} />
                <div class="guide-over__links" data-testid="guide-links">
                  {links.safeApp && <ExternalLink href={links.safeApp} label={GUIDE_TEXTS.safeAppLink} primary testid="guide-link-safe-app" />}
                  <ExternalLink href={links.exposure} label={GUIDE_TEXTS.exposureLink} primary={!links.safeApp} testid="guide-link-exposure" />
                </div>
              </>
            )}
          </div>
          <div class="guide-over__foot">
            <div class="guide-over__nav">
              <button type="button" class="btn btn--secondary" data-testid="guide-back" onClick={back}>
                {GUIDE_TEXTS.back}
              </button>
              {view.step < 2 && (
                <button type="button" class="btn btn--primary" data-testid="guide-next" onClick={next}>
                  {GUIDE_TEXTS.next}
                </button>
              )}
            </div>
            <button type="button" class="btn btn--quiet" data-testid="guide-later" onClick={onClose}>
              {GUIDE_TEXTS.later}
            </button>
          </div>
        </>
      )}
    </OverModal>
  )
}

// The recovery words at setup and their check (issues #274 and #279; design/components.css, 12):
// 24 words by default, numbered down each column, in DM Mono, under a lead that warns never to tell
// anyone; one quiet button under the words switches to 12, and on 12 a line over the words says what
// the shorter phrase means. Then the check, three words, a word at a time (lib/word-check.ts). The
// design catalog routes here (play/catalog.tsx, /words/…) with sample words, from which no key
// comes. The wallet gives WordsView and WordCheckView its own words: they are drawn as text alone,
// never in an attribute, a route or a title, and copying them is refused.

import type { ComponentChildren } from 'preact'
import { useState } from 'preact/hooks'
import { type WordQuestion, wordCheck } from '../lib/word-check'
import { ErrorLine, Screen, ScreenFoot, type StepSpec } from '../ui'

export type WordCount = 24 | 12

export const WORD_TEXTS = {
  title: (n: WordCount) => `Your ${n} words`,
  lead: 'Write them down in order.',
  // after the lead, in its paragraph: the stressed words, then the rest of the sentence
  warning: { stressed: 'Never tell anyone', rest: ', not even us.' },
  // only on 12, over the words
  hint: '12 words: shorter, not ready for stronger keys.',
  swap: (n: WordCount) => `Use ${n} words instead`,
  shown: (n: WordCount) => `Showing ${n} words.`,
  // after a switch in the wallet, which draws a new seed
  fresh: 'These words are new. Any you wrote down before won’t work.',
  written: 'I wrote them down',
  checkTitle: 'Check your words',
  wrong: (at: number) => `That isn’t word #${at}. Look at your words again.`,
  again: 'Show my words again',
  checked: (n: WordCount) => `All three match your ${n} words.`,
}

/** Sample words from the BIP-39 list for the catalog, eight letters at the longest. */
export const SAMPLE_WORDS: Record<WordCount, string[]> = {
  24: ['winter', 'able', 'ridge', 'timber', 'frost', 'umbrella', 'marble', 'meadow', 'anchor', 'maple', 'orbit', 'together', 'pepper', 'velvet', 'thunder', 'cabin', 'echo', 'silver', 'puzzle', 'december', 'ocean', 'river', 'pilot', 'mountain'],
  12: ['basket', 'lunar', 'garden', 'evidence', 'island', 'jacket', 'kitten', 'lemon', 'mango', 'noble', 'oyster', 'universe'],
}

const other = (n: WordCount): WordCount => (n === 24 ? 12 : 24)

/** The setup's steps, the words' step named for their count; `at` the step at hand. */
export const setupSteps = (n: WordCount, at: number): StepSpec => ({
  label: 'Setting up your wallet',
  steps: ['Choose a lock', WORD_TEXTS.title(n), WORD_TEXTS.checkTitle, 'Your Winterlock Wallet'],
  at,
})

/** The catalog's route, /words/<count>, and /confirm after it for the check; 24 where the route
 * names no count. */
export function wordsRoute(p: string[]): { count: WordCount; check: boolean } {
  return { count: p[1] === '12' ? 12 : 24, check: p[2] === 'confirm' }
}

/** The screen a /words/… route opens. */
export function WordsPage(props: { p: string[] }) {
  const r = wordsRoute(props.p)
  return r.check ? <WordCheckScreen count={r.count} /> : <WordsScreen start={r.count} />
}

/** The words never leave the screen for the clipboard, which other programs read. */
const refuse = (e: Event) => e.preventDefault()

/** The words, numbered 01 to 24 (or 12), in order; on night three columns, numbered down each
 * column (.word-grid, by its data-count). */
export function WordGrid(props: { words: string[] }) {
  return (
    <div class="word-grid" data-testid="words" translate={false} onCopy={refuse} onCut={refuse} onDragStart={refuse}>
      <ol class="word-grid__list" data-count={props.words.length}>
        {props.words.map((w, i) => (
          <li key={i} class="word-grid__item">
            <span class="word-grid__num">{String(i + 1).padStart(2, '0')}</span>
            <span class="word-grid__word">{w}</span>
          </li>
        ))}
      </ol>
    </div>
  )
}

/** The lead and the warning after it, its stressed words in .word-warning. */
export function Lead() {
  return (
    <p>
      {WORD_TEXTS.lead} <strong class="word-warning">{WORD_TEXTS.warning.stressed}</strong>
      {WORD_TEXTS.warning.rest}
    </p>
  )
}

/** The words' screen: the lead with its warning, the `words`, and under them the other count's quiet
 * button where it can still be chosen (`onSwap`), then `foot`. `fresh`: a switch drew these words
 * anew, said over them. A switch says the count shown, and
 * the line on 12, in a polite live region. */
export function WordsView(props: { words: string[]; onSwap?: (n: WordCount) => void; fresh?: boolean; busy?: boolean; back?: string; steps?: StepSpec; children?: ComponentChildren; foot: ComponentChildren }) {
  const count: WordCount = props.words.length === 12 ? 12 : 24
  const [swapped, setSwapped] = useState(false)
  const said = swapped ? [WORD_TEXTS.shown(count), props.fresh && WORD_TEXTS.fresh, count === 12 && WORD_TEXTS.hint].filter(Boolean).join(' ') : ''
  return (
    <Screen title={WORD_TEXTS.title(count)} back={props.back} steps={props.steps} testid="words-screen" data={{ count: String(count) }}>
      <Lead />
      <span class="sr-only" aria-live="polite">
        {said}
      </span>
      {props.fresh && (
        <p class="word-length__hint" data-testid="words-fresh">
          {WORD_TEXTS.fresh}
        </p>
      )}
      {count === 12 && (
        <p class="word-length__hint" data-testid="word-hint">
          {WORD_TEXTS.hint}
        </p>
      )}
      <WordGrid words={props.words} />
      {props.onSwap && (
        <button
          type="button"
          class="word-length__swap"
          data-testid="word-swap"
          disabled={props.busy}
          onClick={() => {
            setSwapped(true)
            props.onSwap!(other(count))
          }}
        >
          {WORD_TEXTS.swap(other(count))}
        </button>
      )}
      {props.children}
      <ScreenFoot testid="words-actions">{props.foot}</ScreenFoot>
    </Screen>
  )
}

/** Setup's words in the catalog, sample words, `start` of them first. */
export function WordsScreen(props: { start: WordCount }) {
  const [count, setCount] = useState<WordCount>(props.start)
  return (
    <WordsView
      words={SAMPLE_WORDS[count]}
      onSwap={setCount}
      steps={setupSteps(count, 1)}
      foot={
        <a class="btn btn--primary" href={`#/words/${count}/confirm`} data-testid="words-written">
          {WORD_TEXTS.written}
        </a>
      }
    />
  )
}

/** The same order on every visit, so a catalog state shows the same questions; the seeds picked so
 * an eight-letter word is among the choices. */
const CHECK_SEED: Record<WordCount, number> = { 24: 5, 12: 1 }
function fixedRandom(seed: number) {
  let s = seed
  return (n: number) => {
    s = (s * 48271) % 2147483647
    return s % n
  }
}

/** The check of the written words, a word at a time (.word-check): `questions` (lib/word-check.ts),
 * each a word among four of the person's own; a wrong pick says so, and the way on is `again`, the
 * words once more. Once all match, `next`. `steps`: the step bar, by whether all match. */
export function WordCheckView(props: { count: WordCount; questions: WordQuestion[]; back?: string; onBack?: () => void; steps?: (done: boolean) => StepSpec | undefined; again: ComponentChildren; next?: ComponentChildren }) {
  const { count, questions } = props
  const [at, setAt] = useState(0)
  const [wrong, setWrong] = useState<string | null>(null)
  const q = questions[at]
  return (
    <Screen title={WORD_TEXTS.checkTitle} back={props.back} onBack={props.onBack} steps={props.steps?.(!q)} testid="words-check" data={{ count: String(count) }}>
      {q ? (
        <fieldset key={q.position} class="word-check" data-testid="word-check" data-position={q.position} translate={false} disabled={!!wrong}>
          <legend class="word-check__ask">
            Word #{q.position}{' '}
            <span class="word-check__count">
              <span class="sr-only">, </span>
              {at + 1} of {questions.length}
            </span>
          </legend>
          <div class="word-check__choices">
            {q.choices.map((c) => (
              <button key={c} type="button" class="btn btn--secondary word-check__choice" data-testid="check-choice" onClick={() => (c === q.answer ? setAt(at + 1) : setWrong(WORD_TEXTS.wrong(q.position)))}>
                {c}
              </button>
            ))}
          </div>
        </fieldset>
      ) : (
        <p data-testid="words-checked">{WORD_TEXTS.checked(count)}</p>
      )}
      <ErrorLine error={wrong} />
      {!q && props.next && <ScreenFoot testid="words-actions">{props.next}</ScreenFoot>}
      {wrong && <ScreenFoot testid="words-actions">{props.again}</ScreenFoot>}
    </Screen>
  )
}

/** The check in the catalog, of the sample words. Setup's by default; another flow's
 * (screens/security.tsx) gives its words' route, `back`, its `steps`, and `next`, the way on once
 * all three match. */
export function WordCheckScreen(props: { count: WordCount; back?: string; steps?: StepSpec; next?: { href: string; label: string } }) {
  const words = props.back ?? `/words/${props.count}`
  return (
    <WordCheckView
      count={props.count}
      questions={wordCheck(SAMPLE_WORDS[props.count], fixedRandom(CHECK_SEED[props.count]))}
      back={words}
      steps={(done) => props.steps ?? setupSteps(props.count, done ? 3 : 2)}
      again={
        <a class="btn btn--primary" href={`#${words}`} data-testid="check-show-again">
          {WORD_TEXTS.again}
        </a>
      }
      next={
        props.next && (
          <a class="btn btn--primary" href={`#${props.next.href}`} data-testid="words-next">
            {props.next.label}
          </a>
        )
      }
    />
  )
}

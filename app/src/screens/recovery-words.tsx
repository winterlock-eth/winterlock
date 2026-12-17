// The recovery words at setup and their check (issues #274 and #279; design/components.css, 12):
// 24 words by default, numbered down each column, in DM Mono, under a lead that warns never to tell
// anyone; one quiet button under the words switches to 12, and on 12 a line over the words says what
// the shorter phrase means. Then the check, three words, a word at a time (lib/word-check.ts). The
// design catalog routes here (play/catalog.tsx, /words/…): the words are sample words and no key
// comes from them.

import { useState } from 'preact/hooks'
import { wordCheck } from '../lib/word-check'
import { ErrorLine, Screen, type StepSpec } from '../ui'

export type WordCount = 24 | 12

export const WORD_TEXTS = {
  title: (n: WordCount) => `Your ${n} words`,
  lead: 'Write them down in order: your only way back in.',
  // after the lead, in its paragraph, two lines at most at 320 px; its first sentence stressed
  warning: 'Never tell anyone. We never ask; whoever does is scamming you.',
  // only on 12, over the words
  hint: '12 words: shorter to write down, not ready for stronger keys later.',
  swap: (n: WordCount) => `Use ${n} words instead`,
  shown: (n: WordCount) => `Showing ${n} words.`,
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
const setupSteps = (n: WordCount, at: number): StepSpec => ({
  label: 'Setting up your wallet',
  steps: ['Choose a password', WORD_TEXTS.title(n), WORD_TEXTS.checkTitle, 'Your Winterlock Wallet'],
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

/** The words, numbered 01 to 24 (or 12), in order; on night three columns, numbered down each
 * column (.word-grid, by its data-count). */
export function WordGrid(props: { words: string[] }) {
  return (
    <div class="word-grid" data-testid="words">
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

/** The lead and the warning after it, the warning's first sentence stressed (.word-warning). */
function Lead() {
  const cut = WORD_TEXTS.warning.indexOf('. ') + 1
  return (
    <p>
      {WORD_TEXTS.lead} <strong class="word-warning">{WORD_TEXTS.warning.slice(0, cut)}</strong>
      {WORD_TEXTS.warning.slice(cut)}
    </p>
  )
}

/** Setup's words, `start` words first, the other count one quiet button under them, and on 12 the
 * line over them. A switch says the count shown, and the line on 12, in a polite live region. */
export function WordsScreen(props: { start: WordCount }) {
  const [count, setCount] = useState<WordCount>(props.start)
  const [said, setSaid] = useState('')
  const pick = (n: WordCount) => {
    setCount(n)
    setSaid(n === 12 ? `${WORD_TEXTS.shown(n)} ${WORD_TEXTS.hint}` : WORD_TEXTS.shown(n))
  }
  return (
    <Screen title={WORD_TEXTS.title(count)} steps={setupSteps(count, 1)} testid="words-screen" data={{ count: String(count) }}>
      <Lead />
      <span class="sr-only" aria-live="polite">
        {said}
      </span>
      {count === 12 && (
        <p class="word-length__hint" data-testid="word-hint">
          {WORD_TEXTS.hint}
        </p>
      )}
      <WordGrid words={SAMPLE_WORDS[count]} />
      <button type="button" class="word-length__swap" data-testid="word-swap" onClick={() => pick(other(count))}>
        {WORD_TEXTS.swap(other(count))}
      </button>
      <div class="actions">
        <a class="btn btn--primary" href={`#/words/${count}/confirm`} data-testid="words-written">
          {WORD_TEXTS.written}
        </a>
      </div>
    </Screen>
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

/** The check of the written words, a word at a time (.word-check): three of the `count` words, each
 * among four of the person's own; a wrong pick says so, and the way on is the words again. */
export function WordCheckScreen(props: { count: WordCount }) {
  const questions = wordCheck(SAMPLE_WORDS[props.count], fixedRandom(CHECK_SEED[props.count]))
  const [at, setAt] = useState(0)
  const [wrong, setWrong] = useState<string | null>(null)
  const words = `/words/${props.count}`
  const q = questions[at]
  return (
    <Screen title={WORD_TEXTS.checkTitle} back={words} steps={setupSteps(props.count, q ? 2 : 3)} testid="words-check" data={{ count: String(props.count) }}>
      {q ? (
        <fieldset key={q.position} class="word-check" data-testid="word-check" data-position={q.position} disabled={!!wrong}>
          <legend class="word-check__ask">
            Word #{q.position}{' '}
            <span class="word-check__count">
              <span class="sr-only">, </span>
              {at + 1} of {questions.length}
            </span>
          </legend>
          <div class="word-check__choices">
            {q.choices.map((c) => (
              <button key={c} type="button" class="btn btn--secondary word-check__choice" data-testid="check-choice" value={c} onClick={() => (c === q.answer ? setAt(at + 1) : setWrong(WORD_TEXTS.wrong(q.position)))}>
                {c}
              </button>
            ))}
          </div>
        </fieldset>
      ) : (
        <p data-testid="words-checked">{WORD_TEXTS.checked(props.count)}</p>
      )}
      <ErrorLine error={wrong} />
      {wrong && (
        <div class="actions">
          <a class="btn btn--primary" href={`#${words}`} data-testid="check-show-again">
            {WORD_TEXTS.again}
          </a>
        </div>
      )}
    </Screen>
  )
}

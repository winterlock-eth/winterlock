// The recovery words at setup and their check (issues #274 and #279; design/components.css, 12):
// 24 words by default, numbered, in DM Mono, with a switch to 12, and on 12 a hint that says what
// the shorter phrase holds. The switch in one of three looks while they are compared: A, the two
// counts above the words; B, one quiet button under them; C, a two-way toggle in the screen's foot
// beside the next step. The hint stands between the words and the switch. Then the check, a word
// at a time (lib/word-check.ts). The design catalog routes here (play/catalog.tsx, /words/…): the
// words are sample words and no key comes from them.

import { useState } from 'preact/hooks'
import { wordCheck } from '../lib/word-check'
import { ErrorLine, Screen, ScreenFoot, type StepSpec } from '../ui'

export type WordCount = 24 | 12
export type WordLook = 'a' | 'b' | 'c'
export const WORD_LOOKS: WordLook[] = ['a', 'b', 'c']

export const WORD_TEXTS = {
  title: (n: WordCount) => `Your ${n} words`,
  // two lines at most at 320 px, so the words, the switch and the next step fit 600 px
  lead: 'Write them down in order: your only way back in. Never type them into a site.',
  group: 'How many words',
  count: (n: WordCount) => `${n} words`,
  // one line at 320 px; a no-break space between each number and "bits", so neither wraps alone
  hint: '12 words: 128\u00a0bits, less secure than 24 (256\u00a0bits).',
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

/** The catalog's route, /words/<look>/<count>, and /confirm after it for the check; A and 24 where
 * the route names neither. */
export function wordsRoute(p: string[]): { look: WordLook; count: WordCount; check: boolean } {
  return { look: WORD_LOOKS.includes(p[1] as WordLook) ? (p[1] as WordLook) : 'a', count: p[2] === '12' ? 12 : 24, check: p[3] === 'confirm' }
}

/** The screen a /words/… route opens. */
export function WordsPage(props: { p: string[] }) {
  const r = wordsRoute(props.p)
  return r.check ? <WordCheckScreen look={r.look} count={r.count} /> : <WordsScreen look={r.look} start={r.count} />
}

/** The words, numbered 01 to 24 (or 12), three columns of eight on night, row by row (.word-grid). */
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

/** The two counts, the one shown pressed (.word-length): A's above the words, C's in the foot, its
 * choices the numbers alone with " words" said. */
export function WordLength(props: { count: WordCount; pick: (n: WordCount) => void; foot?: boolean }) {
  return (
    <div class={props.foot ? 'word-length word-length--foot' : 'word-length'} role="group" aria-label={WORD_TEXTS.group} data-testid="word-length">
      {([24, 12] as const).map((n) => (
        <button key={n} type="button" class="btn btn--quiet" aria-pressed={props.count === n} data-count={n} onClick={() => props.pick(n)}>
          {props.foot ? (
            <>
              {n}
              <span class="sr-only"> words</span>
            </>
          ) : (
            WORD_TEXTS.count(n)
          )}
        </button>
      ))}
    </div>
  )
}

/** Setup's words, `start` words first, the switch in `look`. A switch says the count shown, and
 * the hint on 12, in a polite live region. */
export function WordsScreen(props: { look: WordLook; start: WordCount }) {
  const [count, setCount] = useState<WordCount>(props.start)
  const [said, setSaid] = useState('')
  const pick = (n: WordCount) => {
    setCount(n)
    setSaid(n === 12 ? `${WORD_TEXTS.shown(n)} ${WORD_TEXTS.hint}` : WORD_TEXTS.shown(n))
  }
  const hint = count === 12 && (
    <p class="word-length__hint" data-testid="word-hint">
      {WORD_TEXTS.hint}
    </p>
  )
  const written = (
    <a class="btn btn--primary" href={`#/words/${props.look}/${count}/confirm`} data-testid="words-written">
      {WORD_TEXTS.written}
    </a>
  )
  return (
    <Screen title={WORD_TEXTS.title(count)} steps={setupSteps(count, 1)} testid="words-screen" data={{ look: props.look, count: String(count) }}>
      <p>{WORD_TEXTS.lead}</p>
      <span class="sr-only" aria-live="polite">
        {said}
      </span>
      {props.look === 'a' && <WordLength count={count} pick={pick} />}
      {props.look === 'a' && hint}
      <WordGrid words={SAMPLE_WORDS[count]} />
      {props.look === 'b' && hint}
      {props.look === 'b' && (
        <button type="button" class="word-length__swap" data-testid="word-swap" onClick={() => pick(other(count))}>
          {WORD_TEXTS.swap(other(count))}
        </button>
      )}
      {props.look === 'c' ? (
        <ScreenFoot testid="words-foot">
          {hint}
          <WordLength count={count} pick={pick} foot />
          {written}
        </ScreenFoot>
      ) : (
        <div class="actions">{written}</div>
      )}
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
export function WordCheckScreen(props: { look: WordLook; count: WordCount }) {
  const questions = wordCheck(SAMPLE_WORDS[props.count], fixedRandom(CHECK_SEED[props.count]))
  const [at, setAt] = useState(0)
  const [wrong, setWrong] = useState<string | null>(null)
  const words = `/words/${props.look}/${props.count}`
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

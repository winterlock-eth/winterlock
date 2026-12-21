// The recovery words at setup and their check (issues #274 and #279; design/components.css, 12):
// 24 words by default, numbered down each column, in DM Mono, under a lead that warns never to tell
// anyone; one quiet button under the words switches to 12, and on 12 a line over the words says what
// the shorter phrase means. Then the check, three words, a word at a time (lib/word-check.ts). The
// wallet's setup shows a new manager's words here (SetupWords, screens/browser-wallet.tsx). The
// design catalog routes here too (play/catalog.tsx, /words/…): there the words are sample words
// and no key comes from them.

import { useEffect, useRef, useState } from 'preact/hooks'
import { putSetting, remove, setting } from '../lib/db'
import { wordCheck } from '../lib/word-check'
import { ErrorLine, Panel, Progress, Screen, type StepSpec, useAction } from '../ui'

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
  written: 'I wrote them down',
  checkTitle: 'Check your words',
  wrong: (at: number) => `That isn’t word #${at}. Look at your words again.`,
  again: 'Show my words again',
  /** over words made after a reload or a closed panel lost the ones shown before (#118) */
  replaced: 'These are new words. The words shown before weren’t kept and are no longer valid. If you wrote them down, cross them out.',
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

/** The lead and the warning after it, its stressed words in .word-warning. */
export function Lead() {
  return (
    <p>
      {WORD_TEXTS.lead} <strong class="word-warning">{WORD_TEXTS.warning.stressed}</strong>
      {WORD_TEXTS.warning.rest}
    </p>
  )
}

/** Setup's words, `start` words first, the other count one quiet button under them, and on 12 the
 * line over them. A switch says the count shown, and the line on 12, in a polite live region.
 * `real`: setup's own words, `start` of them, and its ways on; else sample words. */
export function WordsScreen(props: { start: WordCount; real?: { words: string[]; replaced: boolean; busy: boolean; error: string | null; onPick(n: WordCount): void; onWritten(): void } }) {
  const { real } = props
  const [picked, setCount] = useState<WordCount>(props.start)
  const count = real ? props.start : picked
  const [said, setSaid] = useState('')
  const pick = (n: WordCount) => {
    // not disabled meanwhile, so the button keeps the focus
    if (real?.busy) return
    if (real) real.onPick(n)
    else setCount(n)
    setSaid(n === 12 ? `${WORD_TEXTS.shown(n)} ${WORD_TEXTS.hint}` : WORD_TEXTS.shown(n))
  }
  return (
    <Screen title={WORD_TEXTS.title(count)} steps={setupSteps(count, 1)} testid="words-screen" data={{ count: String(count) }}>
      {real?.replaced && (
        <Panel tone="warn" testid="words-new">
          <p>{WORD_TEXTS.replaced}</p>
        </Panel>
      )}
      <Lead />
      <span class="sr-only" aria-live="polite">
        {said}
      </span>
      {count === 12 && (
        <p class="word-length__hint" data-testid="word-hint">
          {WORD_TEXTS.hint}
        </p>
      )}
      <WordGrid words={real?.words ?? SAMPLE_WORDS[count]} />
      <button type="button" class="word-length__swap" data-testid="word-swap" onClick={() => pick(other(count))}>
        {WORD_TEXTS.swap(other(count))}
      </button>
      <ErrorLine error={real?.error ?? null} />
      <div class="actions">
        {real ? (
          <button type="button" class="btn btn--primary" data-testid="words-written" disabled={real.busy} onClick={real.onWritten}>
            {WORD_TEXTS.written}
          </button>
        ) : (
          <a class="btn btn--primary" href={`#/words/${count}/confirm`} data-testid="words-written">
            {WORD_TEXTS.written}
          </a>
        )}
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

const focusOn = (e: HTMLButtonElement | null) => e?.focus()

/** The check of the written words, a word at a time (.word-check): three of the `count` words, each
 * among four of the person's own; a wrong pick says so, and the way on is the words again. Setup's
 * by default; another flow's (screens/security.tsx) gives its words' route, `back`, its `steps`, and
 * `next`, the way on once all three match. `real`: setup's own words, asked at random, and its ways
 * on. The next word's choices take the focus from the pick that went. */
export function WordCheckScreen(props: { count: WordCount; back?: string; steps?: StepSpec; next?: { href: string; label: string }; real?: { words: string[]; onAgain(): void; onChecked(): void } }) {
  const { real } = props
  const [questions] = useState(() => (real ? wordCheck(real.words) : wordCheck(SAMPLE_WORDS[props.count], fixedRandom(CHECK_SEED[props.count]))))
  const [at, setAt] = useState(0)
  const [wrong, setWrong] = useState<string | null>(null)
  const words = props.back ?? `/words/${props.count}`
  const q = questions[at]
  const right = () => (real && at + 1 === questions.length ? real.onChecked() : setAt(at + 1))
  return (
    <Screen title={WORD_TEXTS.checkTitle} back={real ? undefined : words} steps={props.steps ?? setupSteps(props.count, q ? 2 : 3)} testid="words-check" data={{ count: String(props.count) }}>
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
            {q.choices.map((c, i) => (
              <button key={c} ref={i === 0 && at > 0 ? focusOn : undefined} type="button" class="btn btn--secondary word-check__choice" data-testid="check-choice" value={c} onClick={() => (c === q.answer ? right() : setWrong(WORD_TEXTS.wrong(q.position)))}>
                {c}
              </button>
            ))}
          </div>
        </fieldset>
      ) : (
        <p data-testid="words-checked">{WORD_TEXTS.checked(props.count)}</p>
      )}
      <ErrorLine error={wrong} />
      {!q && props.next && (
        <div class="actions">
          <a class="btn btn--primary" href={`#${props.next.href}`} data-testid="words-next">
            {props.next.label}
          </a>
        </div>
      )}
      {wrong && (
        <div class="actions">
          {real ? (
            <button type="button" class="btn btn--primary" data-testid="check-show-again" onClick={real.onAgain}>
              {WORD_TEXTS.again}
            </button>
          ) : (
            <a class="btn btn--primary" href={`#${words}`} data-testid="check-show-again">
              {WORD_TEXTS.again}
            </a>
          )}
        </div>
      )}
    </Screen>
  )
}

const SHOWN = 'flat-words-shown'

/** Notes that setup showed words, and says whether it had before: a reload or a closed panel lost
 * those (#118). Nothing of the words is kept. */
export async function noteWordsShown(db: IDBDatabase): Promise<boolean> {
  if (await setting(db, SHOWN)) return true
  await putSetting(db, SHOWN, true)
  return false
}

/** The keys are made from the words: the next setup starts without the note. */
export const forgetWordsShown = (db: IDBDatabase) => remove(db, 'settings', SHOWN)

/** A new manager's seed and its words: 32 bytes and 24 words, or 16 and 12. */
export interface NewWords {
  seed: Uint8Array
  words: string[]
}

/** Setup's words and their check: 24 made first, 12 once the person asks for them, each length's
 * words the same while this is open. `onDone` gets the seed of the words written down; the copies
 * here are wiped when this closes. */
export function SetupWords(props: { make(n: WordCount): Promise<NewWords>; noteShown(): Promise<boolean>; onDone(seed: Uint8Array): void }) {
  const made = useRef<Partial<Record<WordCount, NewWords>>>({})
  const closed = useRef(false)
  const [count, setCount] = useState<WordCount>(24)
  const [ready, setReady] = useState(false)
  const [replaced, setReplaced] = useState(false)
  const [checking, setChecking] = useState(false)
  const act = useAction()
  useEffect(() => {
    void pick(24)
    return () => {
      closed.current = true
      for (const w of Object.values(made.current)) w.seed.fill(0)
      made.current = {}
    }
  }, [])
  function pick(n: WordCount) {
    return act.run(async () => {
      if (!made.current[n]) {
        const w = await props.make(n)
        // closed while the worker made them
        if (closed.current) return void w.seed.fill(0)
        made.current[n] = w
      }
      // noted before the first words show, so words made after a reload say so
      if (!ready) setReplaced(await props.noteShown())
      setCount(n)
      setReady(true)
    })
  }
  const now = made.current[count]
  if (!ready || !now)
    return (
      <Screen title={WORD_TEXTS.title(count)} steps={setupSteps(count, 1)} testid="words-making">
        <Progress step={act.step} started={act.started} />
        <ErrorLine error={act.error} />
        {act.error && (
          <button type="button" class="btn btn--secondary" onClick={() => void pick(24)}>
            Try again
          </button>
        )}
      </Screen>
    )
  if (checking) return <WordCheckScreen count={count} real={{ words: now.words, onAgain: () => setChecking(false), onChecked: () => props.onDone(now.seed.slice()) }} />
  return <WordsScreen start={count} real={{ words: now.words, replaced, busy: act.busy, error: act.error, onPick: (n) => void pick(n), onWritten: () => setChecking(true) }} />
}

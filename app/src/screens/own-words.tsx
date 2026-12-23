// This wallet's own recovery words and their check (#274, #279): at the setup, before anything is
// made (screens/browser-wallet.tsx), and from Security (screens/security.tsx). The words are read
// from the sealed keys as the screen opens and held in its memory alone: in no route, title,
// attribute or record; what holds them is emptied as the screen closes.

import { useEffect, useRef, useState } from 'preact/hooks'
import { type WordQuestion, wordCheck } from '../lib/word-check'
import { ErrorLine, Progress, Screen, type StepSpec, useAction } from '../ui'
import { WORD_TEXTS, WordCheckView, type WordCount, WordsView } from './recovery-words'

export const OWN_TEXTS = {
  reading: 'Reading your recovery words',
  drawing: 'Making new words',
  saving: 'Saving that you checked them',
  next: 'Continue',
  retry: 'Try again',
}

export interface WordsSource {
  /** the words of the wallet's seed; `replaceable`: the other count can still be chosen */
  read(): Promise<{ words: string[]; replaceable: boolean }>
  /** another seed, of `n` words, in this one's place */
  choose?(n: WordCount): Promise<void>
  /** keeps that the person has checked their written copy */
  checked(): Promise<void>
}

const countOf = (words: string[]): WordCount => (words.length === 12 ? 12 : 24)

/** The words, then three of them asked. The other count can be chosen until the person says they
 * wrote the words down: after that nothing here changes them. `onDone`: the check is saved. */
export function OwnWords(props: { source: WordsSource; back?: string; steps?: (n: WordCount, at: number) => StepSpec; onDone: () => void }) {
  const { source, steps } = props
  const act = useAction()
  const [shown, setShown] = useState<{ words: string[]; replaceable: boolean } | null>(null)
  const [fresh, setFresh] = useState(false)
  const [written, setWritten] = useState(false)
  const [questions, setQuestions] = useState<WordQuestion[] | null>(null)
  const held = useRef({ gone: false, words: [] as string[], questions: [] as WordQuestion[] })
  const empty = () => {
    const h = held.current
    h.words.fill('')
    for (const q of h.questions) {
      q.answer = ''
      q.choices.fill('')
    }
  }
  async function read() {
    const got = await source.read()
    if (held.current.gone) return void got.words.fill('')
    empty()
    held.current.words = got.words
    setShown(got)
  }
  const open = () => act.run(async (step) => (step(OWN_TEXTS.reading), await read()))
  useEffect(() => {
    void open()
    return () => {
      held.current.gone = true
      empty()
    }
  }, [])
  const swap = (n: WordCount) =>
    act.run(async (step) => {
      step(OWN_TEXTS.drawing)
      // the words on screen can't be gone on with meanwhile, and go if the new ones can't be read
      try {
        await source.choose!(n)
        setFresh(true)
      } finally {
        await read().catch((e) => {
          setShown(null)
          throw e
        })
      }
    })
  const status = (
    <>
      <ErrorLine error={act.error} />
      <Progress step={act.step} started={act.started} />
    </>
  )
  if (!shown)
    return (
      <Screen title="Your recovery words" back={props.back} testid="words-opening">
        {status}
        {act.error && (
          <button type="button" class="btn btn--secondary" data-testid="words-retry" onClick={open}>
            {OWN_TEXTS.retry}
          </button>
        )}
      </Screen>
    )
  const count = countOf(shown.words)
  if (questions)
    return (
      <WordCheckView
        count={count}
        questions={questions}
        onBack={() => setQuestions(null)}
        steps={steps && ((done) => steps(count, done ? 3 : 2))}
        again={
          <button type="button" class="btn btn--primary" data-testid="check-show-again" onClick={() => setQuestions(null)}>
            {WORD_TEXTS.again}
          </button>
        }
        next={
          <>
            {status}
            <button
              type="button"
              class="btn btn--primary"
              data-testid="words-next"
              disabled={act.busy}
              onClick={() => act.run(async (step) => (step(OWN_TEXTS.saving), await source.checked(), true)).then((ok) => ok && !held.current.gone && props.onDone())}
            >
              {OWN_TEXTS.next}
            </button>
          </>
        }
      />
    )
  return (
    <WordsView
      words={shown.words}
      onSwap={source.choose && shown.replaceable && !written ? swap : undefined}
      fresh={fresh}
      busy={act.busy}
      back={props.back}
      steps={steps?.(count, 1)}
      foot={
        <button
          type="button"
          class="btn btn--primary"
          data-testid="words-written"
          disabled={act.busy}
          onClick={() => {
            setWritten(true)
            held.current.questions = wordCheck(shown.words)
            setQuestions(held.current.questions)
          }}
        >
          {WORD_TEXTS.written}
        </button>
      }
    >
      {(act.busy || act.error) && status}
    </WordsView>
  )
}

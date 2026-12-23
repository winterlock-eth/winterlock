// The setup's own steps on the play page (play/states-setup-steps.ts), after its lock: the wallet's
// screens (screens/own-words.tsx, setup-review.tsx) on sample words, from which no key comes.
// Nothing is made here: Start leads to the sample wallet's Home, "Creating your wallet…" over it.

import { useMemo, useState } from 'preact/hooks'
import { OwnWords, type WordsSource } from '../screens/own-words'
import { SAMPLE_WORDS, type WordCount, setupSteps } from '../screens/recovery-words'
import { SetupReview } from '../screens/setup-review'
import { go, useAction } from '../ui'
import { READY_OVER } from './states-welcome'
import { WALLET } from './world'

/** `words`: from the words on; `half`: an earlier version's half-made wallet; `last`: the last
 * screen, `closed` with no setup to be had today, `failed` after a Start that failed. */
export type SetupStep = 'words' | 'half' | 'last' | 'closed' | 'failed'
export const SETUP_STEP: { at: SetupStep | null } = { at: null }
export const SETUP_STEP_ROUTE = '/setup/review'

const CLOSED = ['Today’s free setups on Ethereum are used up. They reset at 02:00 your time.']

/** Sample words in the place of a wallet's; another count is the other sample. */
export function sampleSource(start: WordCount, replaceable: boolean): WordsSource {
  let n = start
  return {
    read: async () => ({ words: [...SAMPLE_WORDS[n]], replaceable }),
    choose: async (next) => void (n = next),
    checked: async () => {},
  }
}

export function SetupSteps({ at }: { at: SetupStep }) {
  const act = useAction()
  const [step, setStep] = useState(at)
  const source = useMemo(() => sampleSource(at === 'half' ? 12 : 24, at !== 'half'), [])
  const [count, setCount] = useState<WordCount>(24)
  if (step === 'words' || step === 'half') {
    const kept: WordsSource = { ...source, checked: async () => setCount((await source.read()).words.length === 12 ? 12 : 24) }
    return <OwnWords source={kept} back={step === 'half' ? undefined : '/'} steps={setupSteps} onDone={() => setStep('last')} />
  }
  return (
    <SetupReview
      safe={WALLET}
      words={count}
      closed={step === 'closed' ? CLOSED : null}
      act={step === 'failed' ? { ...act, error: 'The relayer couldn’t send your setup. Try again shortly.' } : act}
      onStart={() => {
        READY_OVER.at = 'create'
        go('/')
      }}
    />
  )
}

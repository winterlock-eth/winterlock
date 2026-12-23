// The setup's own steps on the play page (play/states-setup-steps.ts), after its lock: the wallet's
// screens (screens/own-words.tsx, setup-review.tsx) on sample words, from which no key comes.
// Nothing is made here: Start leads to the sample wallet's Home, "Creating your wallet…" over it.

import { useMemo, useState } from 'preact/hooks'
import type { Found, FoundState } from '../lib/flat-owner'
import { WordsError } from '../lib/flat-owner'
import { FinishRestore, RestoreWallet, type Restorer } from '../screens/restore-wallet'
import { GuardedWords, OwnWords, type WordsSource } from '../screens/own-words'
import { SAMPLE_WORDS, type WordCount, setupSteps } from '../screens/recovery-words'
import { SetupReview } from '../screens/setup-review'
import { go, useAction } from '../ui'
import { READY_OVER } from './states-welcome'
import { CHAIN, OWNER, WALLET } from './world'

/** `words`: from the words on; `half`: an earlier version's half-made wallet; `last`: the last
 * screen; `restore`: the words typed in, a FoundState the wallet they rule, `finish` a restoring
 * that stopped midway; `gate`: Security's words behind the lock; `reminder`: on Home
 * (play/catalog.tsx); the last screen `closed` with no setup to be had today, `failed` after a Start that failed. */
export type SetupStep = 'words' | 'half' | 'last' | 'closed' | 'failed' | 'restore' | FoundState | 'finish' | 'gate' | 'reminder'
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

const foundAs = (state: FoundState): Found => ({ chain: CHAIN, owner: OWNER, safe: WALLET, words: 24, state })
/** Counts what is typed, as the wallet does, and finds the sample wallet for any 12 or 24 words. */
const SAMPLE_RESTORER: Restorer = {
  find: async (text) => {
    const n = text.split(/\s+/).filter(Boolean).length
    if (n !== 12 && n !== 24) throw new WordsError('count', n)
    return foundAs('live')
  },
  restore: async () => {},
  forget: () => {},
}

export function SetupSteps({ at }: { at: SetupStep }) {
  const act = useAction()
  const [step, setStep] = useState(at)
  const source = useMemo(() => sampleSource(at === 'half' ? 12 : 24, at !== 'half'), [])
  const [count, setCount] = useState<WordCount>(24)
  const home = () => {
    READY_OVER.at = 'create'
    go('/')
  }
  if (step === 'gate') return <GuardedWords source={sampleSource(12, false)} backup={{ words: 12, checked: false }} />
  if (step === 'finish') return <FinishRestore safe={WALLET} finish={async () => {}} onDone={home} />
  if (step === 'restore' || step === 'live' || step === 'absent' || step === 'manager' || step === 'safe' || step === 'other')
    return <RestoreWallet by={SAMPLE_RESTORER} networks={step === 'absent'} networkName={() => 'Ethereum'} start={step === 'restore' ? undefined : foundAs(step)} onDone={step === 'absent' ? () => setStep('last') : home} />
  if (step === 'words' || step === 'half') {
    const kept: WordsSource = { ...source, checked: async () => setCount((await source.read()).words.length === 12 ? 12 : 24) }
    return <OwnWords source={kept} back={step === 'half' ? undefined : '/'} steps={setupSteps} onDone={() => setStep('last')} />
  }
  return (
    <SetupReview
      safe={WALLET}
      words={count}
      closed={step === 'closed' ? CLOSED : null}
      act={step === 'failed' ? { ...act, error: 'Your wallet isn’t set up yet: our service couldn’t send it to the network. Try again shortly.' } : act}
      onStart={home}
    />
  )
}

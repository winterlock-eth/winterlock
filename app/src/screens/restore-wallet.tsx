// A wallet back from its recovery words (#274; lib/flat-owner.ts, findFromWords, restoreWallet), from
// "I have a wallet", "Winterlock recovery words" (screens/side-doors.tsx): its network, the words typed in, the wallet they rule with
// its address, and only then anything written or sent. This browser gets a payment key of its own;
// no key that was used before comes back. The typed words are held by their field alone, emptied
// once they are read and as the screen closes, and no refusal repeats one.

import { useEffect, useRef, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { type Found, WordsError } from '../lib/flat-owner'
import { ErrorLine, HoldButton, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { ChooseNetwork } from './setup-network'
import { WalletAddress } from './setup-review'
import { HAVE_ROUTE } from './side-doors'

export const RESTORE_TEXTS = {
  title: 'Your recovery words',
  lead: 'Type your 12 or 24 words in order.',
  field: 'Recovery words',
  find: 'Find my wallet',
  refused: {
    count: (n: number) => `Recovery words are 12 or 24 words. You typed ${n}.`,
    word: (n: number) => `Word #${n} isn’t a recovery word. Check its spelling.`,
    checksum: () => 'These words don’t belong together. Check each word and their order.',
  },
  found: {
    live: { title: 'Your wallet', lead: 'These words restore this wallet.' },
    absent: { title: 'No wallet yet', lead: (network: string) => `These words have no wallet on ${network} yet. This would be its address.` },
    manager: { title: 'Can’t restore it', lead: 'These words don’t manage this wallet any more. Its manager key was changed.' },
    safe: { title: 'Can’t restore it', lead: 'This wallet’s signers or settings were changed. These words alone can’t restore it.' },
    other: { title: 'Can’t restore it', lead: 'Winterlock found this wallet, but can’t restore it safely.' },
  },
  others: 'This browser gets a new payment key. Any other browser can’t pay from this wallet afterwards.',
  untouched: 'Nothing was changed.',
  restore: 'Hold to restore',
  create: 'Create it',
  network: 'Another network',
  again: 'Type other words',
  half: { title: 'Restoring your wallet', lead: 'This wallet isn’t fully restored yet. Finish to pay from this browser.', go: 'Hold to finish' },
}
const T = RESTORE_TEXTS

export interface Restorer {
  /** the wallet the words rule on `chain`, only read; refused words as a WordsError */
  find(text: string, chain: number | undefined, step: (label: string) => void): Promise<Found>
  /** writes the keys and, for a wallet on the network, grants this browser's new key */
  restore(found: Found, step: (label: string) => void): Promise<void>
  /** clears what is kept of the words behind `found` */
  forget(found: Found): void
}

const refusal = (e: unknown) => (e instanceof WordsError ? new Error(T.refused[e.reason](e.n)) : e)

/** `networks`: the build has several, so one is chosen first; `networkName`: what a chain is called. */
export function RestoreWallet(props: { by: Restorer; networks: boolean; networkName: (chain: number) => string; start?: Found; onDone: () => void }) {
  const { by } = props
  const act = useAction()
  const [chain, setChain] = useState<number>()
  const [found, setFound] = useState<Found | null>(props.start ?? null)
  const field = useRef<HTMLTextAreaElement>(null)
  const held = useRef<{ gone: boolean; found: Found | null }>({ gone: false, found: null })
  const drop = () => {
    if (held.current.found) by.forget(held.current.found)
    held.current.found = null
  }
  // the field's text goes with it, wherever the screen goes on to
  const typed = useRef<HTMLTextAreaElement | null>(null)
  useEffect(() => {
    if (field.current) typed.current = field.current
  })
  const wipe = () => {
    if (typed.current) typed.current.value = ''
  }
  useEffect(
    () => () => {
      held.current.gone = true
      wipe()
      drop()
    },
    [],
  )
  const back = () => {
    act.setError(null)
    drop()
    setFound(null)
  }
  if (props.networks && chain === undefined && !found) return <ChooseNetwork restore onChoose={setChain} />

  if (!found) {
    const find = (e: Event) => {
      e.preventDefault()
      if (act.busy) return
      void act.run(async (step) => {
        const got = await by.find(field.current?.value ?? '', chain, step).catch((e) => {
          throw refusal(e)
        })
        if (held.current.gone) return by.forget(got)
        wipe()
        held.current.found = got
        setFound(got)
      })
    }
    return (
      <Screen title={T.title} back={HAVE_ROUTE} onBack={props.networks && !act.busy ? () => (wipe(), act.setError(null), setChain(undefined)) : undefined} testid="restore-words">
        <p>{T.lead}</p>
        <form id="restore-words" onSubmit={find}>
          <label class="field">
            <span class="field__label">{T.field}</span>
            <textarea
              ref={field}
              class="input input--mono"
              rows={6}
              spellcheck={false}
              autocomplete="off"
              autocapitalize="off"
              autocorrect="off"
              translate={false}
              readOnly={act.busy}
              data-testid="restore-entry"
            />
          </label>
        </form>
        <Progress step={act.step} started={act.started} />
        <ScreenFoot testid="restore-foot">
          <ErrorLine error={act.error} />
          <button type="submit" form="restore-words" class="btn btn--primary" data-testid="restore-find" disabled={act.busy}>
            {T.find}
          </button>
        </ScreenFoot>
      </Screen>
    )
  }

  const { state } = found
  const words = T.found[state]
  const go = () => {
    if (act.busy) return
    void act.run(async (step) => (await by.restore(found, step), true)).then((ok) => ok && !held.current.gone && props.onDone())
  }
  return (
    <Screen title={words.title} back="/" onBack={act.busy ? undefined : back} testid="restore-found" data={{ state }}>
      <p>{typeof words.lead === 'string' ? words.lead : words.lead(props.networkName(found.chain))}</p>
      <WalletAddress safe={found.safe} />
      {state === 'live' && <p class="note note--pending">{T.others}</p>}
      {state !== 'live' && state !== 'absent' && <p>{T.untouched}</p>}
      <Progress step={act.step} started={act.started} />
      <ScreenFoot testid="restore-foot">
        <ErrorLine error={act.error} />
        {state === 'live' && <HoldButton label={T.restore} testid="restore-go" signs disabled={act.busy} onDone={go} />}
        {state === 'absent' && (
          <button type="button" class="btn btn--primary" data-testid="restore-create" disabled={act.busy} onClick={go}>
            {T.create}
          </button>
        )}
        {state === 'absent' && props.networks ? (
          <button type="button" class="btn btn--secondary" data-testid="restore-network" disabled={act.busy} onClick={() => (back(), setChain(undefined))}>
            {T.network}
          </button>
        ) : (
          state !== 'live' && (
            <button type="button" class={`btn btn--${state === 'absent' ? 'secondary' : 'primary'}`} data-testid="restore-again" disabled={act.busy} onClick={back}>
              {T.again}
            </button>
          )
        )}
      </ScreenFoot>
    </Screen>
  )
}

/** A restoring that stopped after its keys were saved, before the network had this browser's key. */
export function FinishRestore(props: { safe: Address; finish: (step: (label: string) => void) => Promise<void>; onDone: () => void }) {
  const act = useAction()
  return (
    <Screen title={T.half.title} testid="restore-half">
      <p>{T.half.lead}</p>
      <WalletAddress safe={props.safe} />
      <p class="note note--pending">{T.others}</p>
      <Progress step={act.step} started={act.started} />
      <ScreenFoot testid="restore-foot">
        <ErrorLine error={act.error} />
        <HoldButton label={T.half.go} testid="restore-finish" signs disabled={act.busy} onDone={() => void (act.busy || act.run(async (step) => (await props.finish(step), true)).then((ok) => ok && props.onDone()))} />
      </ScreenFoot>
    </Screen>
  )
}

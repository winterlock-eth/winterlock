// The recovery words typed in: over any screen whose request the wallet's manager key signs while this
// browser has none of its words (lib/words-ask.ts), and as a step of their change
// (screens/change-words.tsx). The field alone holds them. It is emptied once they are taken, and as
// the screen closes, and nothing shown repeats one.
import { useEffect, useRef, useState } from 'preact/hooks'
import { Refused } from '../lib/keylog'
import { WORDS_CLOSED, type WordsAsk, wordPrompts } from '../lib/words-ask'
import { ErrorLine, Panel, Progress, useAction } from '../ui'

export const WORDS_ASK_TEXTS = {
  title: 'Type your recovery words',
  lead: 'Your words approve this. Winterlock uses them once and doesn’t keep them.',
  replaced: 'Your words were changed, so the ones in this browser don’t count any more. Type the new ones.',
  field: 'Recovery words, in order',
  reading: 'Checking your words',
  go: 'Approve',
  cancel: 'Cancel',
}

/** `onTake` gets the text and answers whether the words were taken. The button that sends it is the
 * screen's own, with `form={testid}`. */
export function TypedWords(props: { testid: string; busy: boolean; onTake: (text: string) => Promise<boolean> }) {
  const field = useRef<HTMLTextAreaElement | null>(null)
  useEffect(() => {
    const el = field.current
    return () => { if (el) el.value = '' }
  }, [])
  async function take(e: Event) {
    e.preventDefault()
    const el = field.current
    if (!el || props.busy) return
    if (await props.onTake(el.value)) el.value = ''
  }
  return (
    <form id={props.testid} onSubmit={take}>
      <label class="field">
        <span class="field__label">{WORDS_ASK_TEXTS.field}</span>
        <textarea ref={field} class="input input--mono" rows={6} spellcheck={false} autocomplete="off" autocapitalize="off" autocorrect="off"
          translate={false} readOnly={props.busy} data-testid={props.testid} />
      </label>
    </form>
  )
}

interface Open { ask: WordsAsk; end(taken: boolean): void }

/** Mounted within VaultGate, beside the phone's exchange. Another route, a lock, or closing the
 * dialog ends the request that asked. */
export function WordsPrompt(props: { db: IDBDatabase }) {
  const [open, setOpen] = useState<Open | null>(null)
  useEffect(() => {
    let pending: Open | null = null
    wordPrompts.set(props.db, ask => new Promise((resolve, reject) => {
      if (pending) throw new Refused('Finish typing your words first.')
      pending = {
        ask,
        end(taken) {
          if (pending?.ask !== ask) return
          pending = null
          setOpen(null)
          if (taken) resolve()
          else reject(new Refused(WORDS_CLOSED))
        },
      }
      setOpen(pending)
    }))
    return () => {
      wordPrompts.delete(props.db)
      pending?.end(false)
    }
  }, [props.db])
  return open && <WordsDialog open={open} />
}

function WordsDialog({ open: { ask, end } }: { open: Open }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const act = useAction()
  useEffect(() => { dialog.current?.showModal() }, [])
  const take = async (text: string) => {
    const taken = await act.run(async step => {
      step(WORDS_ASK_TEXTS.reading)
      await ask.take(text)
      return true
    })
    if (taken) end(true)
    return !!taken
  }
  return (
    <dialog ref={dialog} onCancel={() => end(false)} class="companion-dialog" aria-label={WORDS_ASK_TEXTS.title} data-testid="words-ask">
      <div class="body">
        <Panel title={WORDS_ASK_TEXTS.title}>
          <p>{ask.replaced ? WORDS_ASK_TEXTS.replaced : WORDS_ASK_TEXTS.lead}</p>
          <TypedWords testid="words-ask-entry" busy={act.busy} onTake={take} />
        </Panel>
        <Progress step={act.step} started={act.started} />
        <ErrorLine error={act.error} />
        <div class="actions">
          <button type="submit" form="words-ask-entry" class="btn btn--primary" disabled={act.busy} data-testid="words-ask-entry-go">{WORDS_ASK_TEXTS.go}</button>
          <button type="button" class="btn btn--secondary" data-testid="words-ask-cancel" onClick={() => end(false)}>{WORDS_ASK_TEXTS.cancel}</button>
        </div>
      </div>
    </dialog>
  )
}

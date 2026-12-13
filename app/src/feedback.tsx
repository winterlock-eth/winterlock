import { useRef } from 'preact/hooks'

// A fixed destination. Even a screen name or URL may contain account or site details.
const FORM = 'https://github.com/winterlock-eth/winterlock/issues/new?template=tester-feedback.yml'

export function Feedback({ labelled }: { labelled: boolean }) {
  const dialog = useRef<HTMLDialogElement>(null)
  return (
    <>
      <button type="button" class="feedback" aria-label="Feedback" title="Feedback" aria-haspopup="dialog"
        data-testid="feedback" onClick={() => dialog.current?.showModal()}>
        <svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">
          <path d="M3 4h18v13H10l-5 4v-4H3zM7 9h10M7 13h6" />
        </svg>
        {labelled && 'Feedback'}
      </button>
      <dialog ref={dialog} class="feedback-dialog" aria-label="Give feedback">
        <div class="body">
          <h2 class="panel__title">Give feedback</h2>
          <p>Tell us about the extension or the offline phone app. GitHub will open a draft in a new tab. You choose what to post.</p>
          <div class="note note--pending">
            <p><strong>Your report and GitHub username will be public.</strong></p>
            <p>Leave out recovery words, passwords, keys, QR codes, screenshots, logs, addresses and transaction links.</p>
          </div>
          <p class="t-small">For a private report, contact the person who invited you. Winterlock attaches no wallet data.</p>
          <div class="actions">
            <a class="btn btn--primary" href={FORM} target="_blank" rel="noopener noreferrer" data-testid="feedback-github"
              onClick={() => dialog.current?.close()}>Open GitHub issue</a>
            <button type="button" class="btn btn--secondary" onClick={() => dialog.current?.close()}>Cancel</button>
          </div>
        </div>
      </dialog>
    </>
  )
}

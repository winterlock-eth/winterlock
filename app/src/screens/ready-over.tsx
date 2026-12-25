// The panel over Home as the wallet is made, then each path's end (Max, 18 Dec, on Q266: "after
// creating. make a more "on top" look of "home" like a modal on top", "depending on each flow a
// different screen and text"; Q276; design/components.css, 56): Home under the account menu's scrim
// and inert, the small turning mark and the path's words. On the play page (play/states-welcome.ts)
// and after a setup a person starts, in every build (browser-wallet.tsx; Max, Q290, Q298); the
// words in one place, as More options' end waits on Q285.
import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { TurningMark, go } from '../ui'

/** The setup's paths: the welcome's "Create a new wallet", its two side doors and More options,
 * where the phone keeps the keys. */
export type ReadyPath = 'create' | 'wallet' | 'safe' | 'more' | 'phone'

/** What the panel shows: the wallet being made, or a path's end. */
export type ReadyAt = 'creating' | ReadyPath

export const OVER_TEXTS = {
  creating: 'Creating your wallet…',
  ready: 'Your wallet is ready.',
  later: 'Later',
  ends: {
    create: { go: 'Done' },
    wallet: { line: 'Next, send your coins here from your other wallet.', go: 'Show my address' },
    safe: { line: 'Next, add your Safe to sign for it here.', go: 'Add your Safe' },
    // pending Max's Q285
    more: { line: 'Your keys stay encrypted in this browser. You can manage lock settings in Security.', go: 'Done' },
    phone: { line: 'Your keys stay on your phone. It approves each payment and message.', go: 'Done' },
  },
} as const

/** Where a path's button goes: Receive for "I have a wallet", Add a Safe for "I have a Safe";
 * the others close the panel. */
const onwards = (path: ReadyPath, receive: string) => (path === 'wallet' ? receive : path === 'safe' ? '/join' : null)

/** The line under "Your wallet is ready.", where the path has one. */
const lineOf = (at: ReadyAt) => (at === 'creating' ? undefined : (OVER_TEXTS.ends[at] as { line?: string }).line)

/** A modal panel over a dimmed, inert screen (`under`): the night scrim, focus into the panel
 * while open (and back to `under` when it closes), and Escape while `canClose`. */
export function OverModal(props: {
  open: boolean
  canClose?: boolean
  onClose?: () => void
  labelledBy: string
  /** changes when the modal's view changes, moving focus into the new view */
  focusKey?: unknown
  testid?: string
  data?: Record<string, string | undefined>
  panelClass?: string
  children: ComponentChildren
  under: ComponentChildren
}) {
  const { open, canClose = true, onClose, labelledBy, focusKey, testid, data, panelClass } = props
  const under = useRef<HTMLDivElement>(null)
  const panel = useRef<HTMLDivElement>(null)
  const wasOpen = useRef(false)
  // focus on the panel's first control, or the panel while it has none; on the screen under it once
  // it closes
  useEffect(() => {
    if (open) {
      wasOpen.current = true
      const first = [...(panel.current?.querySelectorAll<HTMLElement>('a[href], button') ?? [])].find((el) => !(el as HTMLButtonElement).disabled)
      ;(first ?? panel.current)?.focus()
    } else if (wasOpen.current) {
      wasOpen.current = false
      under.current?.querySelector<HTMLElement>('a[href], button')?.focus()
    }
  }, [open, focusKey])
  // Escape closes it while closing is allowed
  useEffect(() => {
    if (!open || !canClose) return
    const onKey = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return
      e.preventDefault()
      onClose?.()
    }
    addEventListener('keydown', onKey)
    return () => removeEventListener('keydown', onKey)
  }, [open, canClose, onClose])
  const attrs = data ? Object.fromEntries(Object.entries(data).flatMap(([k, v]) => (v === undefined ? [] : [[`data-${k}`, v]]))) : undefined
  return (
    <>
      <div ref={under} class="ready-under" inert={open}>
        {props.under}
      </div>
      {open && (
        <div class="ready-over" data-testid={testid} {...attrs}>
          <div ref={panel} class={`ready-over__panel${panelClass ? ` ${panelClass}` : ''}`} role="dialog" aria-modal="true" aria-labelledby={labelledBy} tabIndex={-1}>
            {props.children}
          </div>
        </div>
      )}
    </>
  )
}

/** Home (`children`) under the panel. `receive`: the wallet's Receive. `onClose`: Done, Later or
 * Escape closed it. */
export function ReadyOver(props: { at: ReadyAt; receive: string; onClose?: () => void; children: ComponentChildren }) {
  const [open, setOpen] = useState(true)
  const creating = props.at === 'creating'
  const line = lineOf(props.at)
  const close = () => {
    setOpen(false)
    props.onClose?.()
  }
  // a path's button: the panel closes, and its route opens
  const onward = (to: string) => {
    setOpen(false)
    go(to)
  }
  return (
    <OverModal open={open} canClose={!creating} onClose={close} labelledBy="ready-over-words" focusKey={creating} testid="ready-over" data={{ at: props.at }} under={props.children}>
      <TurningMark class="ready-over__mark" />
      <div class="ready-over__words" id="ready-over-words" aria-live="polite" data-testid="ready-over-words">
        <p class="ready-over__title">{creating ? OVER_TEXTS.creating : OVER_TEXTS.ready}</p>
        {line && <p class="ready-over__line">{line}</p>}
      </div>
      {props.at !== 'creating' && <ReadyGo path={props.at} receive={props.receive} close={close} onGo={onward} />}
    </OverModal>
  )
}

/** A path's way on: its button, and Later where the button goes on to another screen. */
function ReadyGo(props: { path: ReadyPath; receive: string; close: () => void; onGo: (to: string) => void }) {
  const to = onwards(props.path, props.receive)
  const label = OVER_TEXTS.ends[props.path].go
  return (
    <div class="ready-over__go">
      {to ? (
        <>
          <button class="btn btn--primary" type="button" data-testid="ready-over-go" onClick={() => props.onGo(to)}>
            {label}
          </button>
          <button class="btn btn--quiet" type="button" data-testid="ready-over-later" onClick={props.close}>
            {OVER_TEXTS.later}
          </button>
        </>
      ) : (
        <button class="btn btn--primary" type="button" data-testid="ready-over-done" onClick={props.close}>
          {label}
        </button>
      )}
    </div>
  )
}

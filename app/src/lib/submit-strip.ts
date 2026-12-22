// The submitting strip's state (screens/submit-strip.tsx; design/components.css, 60; #364): a site's
// transaction or a cancellation going out, from the moment its signed payment is saved in this
// browser (flat-owner.ts, PAYMENT_SAVED), while it is delivered, and until a read of the wallet
// finds it pending no more (browser-wallet.tsx), as Home's block learns it. Its sheet or review
// closes at the save; the delivery goes on here, outliving the screen that started it. A site's
// transaction says Sent once the relayer has put it on its way (PAYMENT_SENT), and Paid for PAID_MS
// once its delivery ended with the receipt the wallet verified. One at a time, as the wallet holds
// one pending payment (flat-owner.ts).
import { type Address, type TransactionReceipt } from 'viem'
import { PAYMENT_SAVED, PAYMENT_SENT } from './flat-owner'
import { sendWaiting } from './send-routes'
import { watchVaultDeletion } from './vault'

export type SubmitKind = 'sending' | 'cancelling'

/** What the strip shows: `kind` while its delivery runs (`delivering`), still pending once `late`
 * (STILL_MS on, or its delivery over and the payment still pending); `sent` once the relayer says a
 * site's transaction is on its way, `paid` once the wallet verified its receipt; `href`, Pending
 * transfer. */
export interface SubmitState {
  kind: SubmitKind
  sent?: true
  paid?: true
  late: boolean
  delivering: boolean
  href: string
}

/** How long a delivery runs before the strip says it is still pending. */
export const STILL_MS = 30_000

/** How long the strip says Paid before it goes. */
export const PAID_MS = 3_000

type Step = (label: string, p?: { done: number; total: number }) => void

let state: (SubmitState & { id: number; after: number }) | null = null
// counts the strip's saves and settles; a wallet read started before its settle is too old to end it
let clock = 0
let timer: ReturnType<typeof setTimeout> | undefined
const watchers = new Set<() => void>()
const rereads = new Set<() => void>()

function set(next: typeof state) {
  state = next
  for (const f of watchers) f()
}

/** The strip now; null while nothing goes out. */
export function submitStrip(): SubmitState | null {
  if (!state) return null
  const { id: _, after: __, ...shown } = state
  return shown
}

/** Calls `f` on each change of the strip; returns its undo. */
export function watchSubmitStrip(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

/** Calls `f` once a delivery settles, to read the wallet again (browser-wallet.tsx); returns its undo. */
export function onSubmitSettled(f: () => void): () => void {
  rereads.add(f)
  return () => rereads.delete(f)
}

/** Where a read of the wallet starts, for submitSeen. */
export const submitClock = () => clock

/** A read of the wallet that started at `asked` (submitClock) found a payment not in a block yet, or none:
 * once the delivery is over, none ends the strip, and one still there makes it late. A read
 * during the delivery, or begun before it settled, changes nothing; one that finds none leaves Paid
 * its time (PAID_MS). */
export function submitSeen(pending: boolean, asked: number) {
  if (!state || state.delivering || asked < state.after) return
  if (!pending) {
    if (state.paid) return
    clearTimeout(timer)
    set(null)
  } else if (!state.late) {
    clearTimeout(timer)
    set({ ...state, paid: undefined, late: true })
  }
}

function begin(kind: SubmitKind, href: string) {
  clearTimeout(timer)
  const id = ++clock
  set({ id, kind, href, late: false, delivering: true, after: Infinity })
  timer = setTimeout(() => {
    if (state?.id === id) set({ ...state, late: true })
  }, STILL_MS)
  return id
}

function settle(id: number, paid: boolean) {
  if (state?.id !== id) return
  set({ ...state, ...(paid ? { paid, late: false } : {}), delivering: false, after: ++clock })
  if (paid) {
    clearTimeout(timer)
    timer = setTimeout(() => {
      if (state?.id === id) set(null)
    }, PAID_MS)
  }
  for (const f of rereads) f()
}

// a wallet deleted takes its strip along: the next one never shows the payment as its own (#387)
watchVaultDeletion(async () => {
  clearTimeout(timer)
  set(null)
})

/** Runs `work`, a payment of `safe` on `chain` signed and delivered, its steps passed to `step`.
 * `saved` resolves once the signed payment is saved in this browser, the strip showing `kind`
 * from then on; it rejects with the work's error where the work fails before. `done` is the
 * work's own outcome, once the strip's delivery has ended: a site's transaction whose work ends with
 * its verified receipt (flat-owner.ts, flatPayment) is Paid. */
export function submit<T>(kind: SubmitKind, chain: number, safe: Address, work: (step: Step) => Promise<T>, step: Step = () => {}) {
  let id: number | undefined
  let paid = false
  let saved!: () => void
  let failed!: (e: unknown) => void
  const savedP = new Promise<void>((resolve, reject) => {
    saved = resolve
    failed = reject
  })
  const done = work((label, p) => {
    step(label, p)
    if (label === PAYMENT_SENT && kind === 'sending' && state && state.id === id) set({ ...state, sent: true })
    if (label !== PAYMENT_SAVED || id !== undefined) return
    id = begin(kind, sendWaiting(chain, safe))
    saved()
  }).then((r) => {
    paid = kind === 'sending' && (r as Partial<TransactionReceipt> | undefined)?.status === 'success'
    return r
  }).finally(() => {
    if (id !== undefined) settle(id, paid)
  })
  done.then(() => saved(), failed)
  return { saved: savedP, done }
}

import { useEffect, useRef, useState } from 'preact/hooks'
import type { Hex } from 'viem'
import type * as AdminWasm from '../wasm/admin.js'
import { adminWasm } from '../lib/admin'
import { short } from '../lib/chain'
import { Refused } from '../lib/keylog'
import { type PhoneAsk, PhoneCancelled, exchanges } from '../lib/signer-exchange'
import { type SignerReply, readSetupCode } from '../lib/signer-request'
import { ErrorLine, Panel, Qr } from '../ui'
import { CodeReader } from './reader'

/** How long each code shows, as on the phone. */
const CODE_MS = 250

/** Over a transaction's code when another one at its nonce was shown before, a cancellation's too. */
export const ANOTHER = 'Your phone may say that you already approved something else with this payment number, because an earlier request here used the same one.'

interface Scan {
  ask: PhoneAsk
  finish(reply?: SignerReply): void
}

// Mounted within VaultGate. Changing routes, locking, or dismissing the modal cancels the exchange.
export function SignerExchange(props: { db: IDBDatabase }) {
  const [scan, setScan] = useState<Scan | null>(null)
  useEffect(() => {
    let pending: Scan | null = null
    exchanges.set(props.db, ask => new Promise((resolve, reject) => {
      if (pending) throw new Refused('Finish the open phone request first.')
      pending = {
        ask,
        finish(reply) {
          if (pending?.ask !== ask) return
          pending = null
          setScan(null)
          if (reply) resolve(reply)
          else reject(new PhoneCancelled())
        },
      }
      setScan(pending)
    }))
    return () => {
      exchanges.delete(props.db)
      pending?.finish()
    }
  }, [props.db])
  return scan && <PhoneScan scan={scan} />
}

function PhoneScan({ scan }: { scan: Scan }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const [progress, setProgress] = useState('')
  const [error, setError] = useState<string | null>(null)
  useEffect(() => { dialog.current?.showModal() }, [])
  function refused(e: Error) {
    setProgress('')
    setError(e.message)
  }
  function take(text: string) {
    try {
      const { have, of, done } = scan.ask.take(text)
      setProgress(done ? 'Checking the reply' : `${have} of ${of} parts`)
      if (done) {
        setError(null)
        scan.ask.check().then(scan.finish, refused)
      }
      return done
    } catch (e) {
      // a whole reply that isn't this request's: said until another one is in, while the phone's
      // code goes round again
      if (!(e instanceof Refused)) throw e
      refused(e)
      return false
    }
  }
  return (
    <dialog ref={dialog} onCancel={() => scan.finish()} class="companion-dialog" aria-label="Offline phone">
      <div class="body">
        <Panel title="Sign on the phone">
          <p>Scan this code with the offline phone. Check the request there, then scan its reply here.</p>
          {scan.ask.another && <p data-testid="signer-another">{ANOTHER}</p>}
          <RequestCode ask={scan.ask} />
          {scan.ask.note && <p data-testid="signer-note">{scan.ask.note}</p>}
        </Panel>
        <CodeReader what="the phone’s reply" onText={take} progress={progress} testid="signer-reader" />
        <ErrorLine error={error} />
        <div class="actions">
          <button type="button" class="btn btn--secondary" data-testid="signer-cancel" onClick={() => scan.finish()}>
            Cancel
          </button>
        </div>
      </div>
    </dialog>
  )
}

/** Reads the phone's setup code: `onRead` gets its manager's public key. */
export function SetupCodeReader({ onRead }: { onRead: (manager: Hex) => void }) {
  const wasm = useRef<typeof AdminWasm>()
  const answer = useRef<AdminWasm.Answer>()
  const [progress, setProgress] = useState('')
  const [ready, setReady] = useState(false)
  const [error, setError] = useState<string | null>(null)
  useEffect(() => {
    let live = true
    adminWasm().then(m => {
      if (!live) return
      wasm.current = m
      answer.current = new m.Answer()
      setReady(true)
    }, e => { if (live) setError(short(e)) })
    return () => {
      live = false
      answer.current?.free()
      answer.current = undefined
    }
  }, [])
  function take(text: string) {
    const { have, of, done } = JSON.parse(answer.current!.take(text))
    setProgress(`${have} of ${of} parts`)
    if (!done) return false
    const bytes = answer.current!.bytes()
    // the next code starts afresh, should this one be another kind
    answer.current!.free()
    answer.current = new wasm.current!.Answer()
    onRead(readSetupCode(bytes))
    return true
  }
  return <>
    {ready && <CodeReader what="its setup code" onText={take} progress={progress} testid="signer-setup-reader" />}
    <ErrorLine error={error} />
  </>
}

/** The request's codes, one after another without an end. */
function RequestCode({ ask }: { ask: PhoneAsk }) {
  const [text, setText] = useState(() => ask.next())
  useEffect(() => {
    const timer = setInterval(() => setText(ask.next()), CODE_MS)
    return () => clearInterval(timer)
  }, [ask])
  return (
    <div class="qr-box" data-testid="signer-request" data-value={text}>
      <Qr text={text} alphanumeric label="Signing request for the offline phone" />
    </div>
  )
}
